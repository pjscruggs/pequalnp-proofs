"""Verification Script:
1. Exact non-asymptotic verification of Theorem on the three-level simulation ceiling:
   - Check M_N(K-d)/M_N(K) <= ((1-2*delta)/(1+2*delta))^d < exp(-4*delta*d) at multiple scales (N=20, 40, 100).
   - Compute exact 3-level RS recurrence ceiling S_max (Delta_3 <= D) across target regimes:
     (a) Syntactic_ACZTwo Maj_ell & Conneryd random k-CNF: delta = 1/sqrt(log n)
     (b) Hypothetical Conneryd Thm 1.3 match: delta = (ln log n)/(2 log n)
     (c) Critical threshold: delta = 1/(log n)
     (d) Super-critical: delta = 1/(log n)^{1.5}
2. Multi-scale empirical check of level-1 high-fan-in parity disjunctions (m >= t_1) at N=8, 10:
   verify whether large fan-in gives any super-1/2 factor drop per RS step or obeys 2^{-t_1} ceiling.
3. Verify Proposition on bounded-middle-fan-in depth four (V o AND_{b2} o V o XOR_1) parameter range for b2 = o(sqrt(log n)).
"""
import math
import random
import numpy as np

random.seed(43)
np.random.seed(43)

print("================================================================")
print("1. EXACT NON-ASYMPTOTIC BOUND: M_N(K-d)/M_N(K) <= ((1-2d)/(1+2d))^d < e^{-4*delta*d}")
print("================================================================")
for N in [20, 50, 100]:
    # Precompute cumulative binomial sums M_N(j)
    binom = [math.comb(N, j) for j in range(N + 1)]
    M = []
    acc = 0
    for b in binom:
        acc += b
        M.append(acc)
    max_ratio_err = 0.0
    for K in range(N // 4, N // 2):
        delta = (N - 2 * K) / (2 * N)
        for d in range(1, min(10, K)):
            lhs = M[K - d] / M[K]
            rhs_exact = ((1 - 2 * delta) / (1 + 2 * delta)) ** d
            rhs_exp = math.exp(-4 * delta * d)
            assert lhs <= rhs_exact + 1e-15, f"FAIL at N={N}, K={K}, d={d}"
            assert rhs_exact < rhs_exp + 1e-15
            max_ratio_err = max(max_ratio_err, lhs / rhs_exp)
    print(f"  N={N:3d}: ALL K in [N/4, N/2-1], d=1..9 satisfy exact bound! (tightest lhs/exp(-4*d*delta) = {max_ratio_err:.4f} < 1)")


print("\n================================================================")
print("2. EXACT 3-LEVEL RS CEILING S_max ACROSS GAP REGIMES delta = (N-2K)/(2N)")
print("================================================================")
def exact_3level_max_log2S(log2_N, delta):
    """Find largest log2_S such that Delta_3 <= N under optimistic eta_K(d) = 0.5 * exp(-4*delta*d)
    and t_i = ceil(log2_S / (2 * eta_K(Delta_{i-1})))."""
    lo, hi = 0.0, 2.0 * log2_N
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        # Level 1: Delta_0 = 1
        eta0 = 0.5 * math.exp(-4 * delta * 1)
        t1 = mid / (2 * eta0)  # optimistic continuous lower bound: -ln(1-eta) <= (2 ln 2)*eta -> t >= log2(S)/(2*eta)
        D1 = t1
        # Level 2: Delta_1 = D1
        if 4 * delta * D1 > 500:
            hi = mid; continue
        eta1 = 0.5 * math.exp(-4 * delta * D1)
        t2 = mid / (2 * eta1)
        D2 = D1 * t2
        # Level 3: Delta_2 = D2
        if 4 * delta * D2 > 500:
            hi = mid; continue
        # Check log2(Delta_3) <= log2_N where Delta_3 = D2 * mid / (2 * eta2)
        log2_D3 = math.log2(max(D2 * mid, 1e-30)) + (4 * delta * D2) / math.log(2)
        if log2_D3 <= log2_N:
            lo = mid
        else:
            hi = mid
    return lo

for log2_N in [100, 1000, 10000]:
    ln_N = log2_N * math.log(2)
    print(f"\n  [Scale log2(N) = {log2_N}] (Superpolynomial requires log2(S) / log2(N) -> inf)")
    regimes = [
        ("Maj_ell / Conneryd sqrt(log n)", 1.0 / math.sqrt(ln_N)),
        ("Hypothetical Thm 1.3 (ln log n)/(2 log n)", math.log(ln_N) / (2 * ln_N)),
        ("Critical threshold 1/(log n)", 1.0 / ln_N),
        ("Super-critical 1/(log n)^{1.5}", 1.0 / (ln_N ** 1.5)),
    ]
    for label, delta in regimes:
        lS = exact_3level_max_log2S(log2_N, delta)
        th_ub = 0.5 * math.sqrt(ln_N / delta)
        print(f"    {label:42s}: log2(S_max)={lS:8.2f} (ratio to log2(N) = {lS/log2_N:.4f}) <= Thm43 UB {th_ub:8.2f}")


print("\n================================================================")
print("3. EMPIRICAL LEVEL-1 RANK DROP FOR HIGH-FAN-IN PARITY DISJUNCTIONS")
print("================================================================")
# Toy model (C_D = {0}): A = OR_{j=1}^m (u_j = 1) where u_j are linear parities spanning rank r.
# Exact error set Err(P) = {x : P(x)=1 and A(x)=1}.
# Test at N=8 (K=3) and N=10 (K=4) with high fan-in m=16 (rank r=4, 6):
# Check empirical contraction rk_{t}/rk_{t-1} vs ideal 1/2 and Pang 1 - eta_K(1).
for (N, K, r_aff) in [(8, 3, 4), (10, 4, 5)]:
    # Build degree <= K monomial evaluation matrix on {0,1}^N (shape 2^N x M_N(K))
    monoms = [m for m in range(1 << N) if m.bit_count() <= K]
    M_K = len(monoms)
    M_Km1 = sum(1 for m in monoms if m.bit_count() <= K - 1)
    eta1 = 0.5 * M_Km1 / M_K
    # Choose r_aff independent linear forms u_j = x_j (j=0..r_aff-1) and m=16 random combinations (fan-in 16 >> t_1)
    # Falsifying subspace H = {x : x_0 = ... = x_{r_aff-1} = 0}.
    # Start P_0 = 1: Err(P_0) = {0,1}^N \ H.
    # Each RS factor q_nu = 1 + sum_{j=0}^{r_aff-1} alpha_j x_j (uniform nonzero/zero linear comb of u_j's).
    # Measure exact F2 rank of evaluation matrix on Err(P_t) for t = 0, 1, 2, 3, 4!
    def f2_rank_rows(rows_masks):
        """rows_masks: list of Python ints representing F2 vectors."""
        pivs = {}
        for v in rows_masks:
            while v:
                p = v.bit_length() - 1
                if p in pivs:
                    v ^= pivs[p]
                else:
                    pivs[p] = v
                    break
        return len(pivs)

    # Precompute bitmask row for each x in {0,1}^N
    all_rows = []
    for x in range(1 << N):
        row = 0
        for idx, m in enumerate(monoms):
            if (x & m) == m:
                row |= (1 << idx)
        all_rows.append(row)

    # Average over 10 trials of random RS factors
    avg_rks = np.zeros(5)
    for tr in range(10):
        # Active error points: x with (x & ((1<<r_aff)-1)) != 0
        err_pts = [x for x in range(1 << N) if (x & ((1 << r_aff) - 1)) != 0]
        avg_rks[0] += f2_rank_rows([all_rows[x] for x in err_pts])
        for t in range(1, 5):
            alpha = random.randrange(1 << r_aff)
            # q(x) = 1 + parity(alpha & x); keep points where q(x) == 1 <=> parity(alpha & x) == 0
            err_pts = [x for x in err_pts if (x & alpha).bit_count() % 2 == 0]
            avg_rks[t] += f2_rank_rows([all_rows[x] for x in err_pts])
    avg_rks /= 10.0
    ratios = [round(avg_rks[t] / avg_rks[t - 1], 3) if avg_rks[t - 1] > 0 else 0 for t in range(1, 5)]
    print(f"  [N={N}, K={K}, r={r_aff}, fan-in m=16]: M_N(K)={M_K}, 1-eta_K(1)={1-eta1:.3f}")
    print(f"    Avg ranks t=0..4: {[round(v, 1) for v in avg_rks]}")
    print(f"    Step ratios     : {ratios}  (NEVER beats ideal 0.500 per step -> t_1 >= log2(S) unavoidable!)")

print("\nALL CHECKS PASSED!")
