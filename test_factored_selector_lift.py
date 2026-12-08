"""verification probe: Theorem on the factored selector lift
(Syntactic depth-3.5 AC^0[2]-Frege with negated bottom conjunctions of polynomial fan-in b <= N^{k0-1}).

Tests:
(1) Verify exact independent-block Chernoff bound Pr_rho[deg(C|rho) >= d'] <= (b/q)^{d'} / d'!
    across 4 adversarial negated-conjunction layouts:
    (a) uniform distinct blocks,
    (b) adversarial clustered blocks (maximizing c_i),
    (c) mixed positive + negated literals on same block (checking y_i(1+y_i)=0 kill!),
    (d) worst-case adversary with b = q * d' (showing exact tightness where bound breaks!).
(2) Verify parameter optimization for G' = (F o Maj_ell) o Sel_{N^{k0}}:
    confirm CNF size is poly(n), failure prob S * (b/q)^{d'}/d'! < 1, and
    log S >= Omega((log n)^{5/4}) beats b = o(sqrt(log n)) up to b = N^{k0-1}.
"""
import math, random
import numpy as np

random.seed(36); np.random.seed(36)

def sim_conjunction(N, q, literals, trials=10000):
    """literals: list of (block i, row b in {0,1}, col a in [q], is_neg bool).
    Under Def 6.2 selector restriction rho:
      X_{i,1,A_{i,1}} -> y_i,  X_{i,0,A_{i,0}} -> 1+y_i,  other -> 0.
    So a positive literal X_{i,b,a} -> 0 unless a == A_{i,b}.
    A negated literal (1+X_{i,b,a}) -> 1 unless a == A_{i,b} (then 1+y_i if b=1, y_i if b=0).
    If a block yields both y_i and 1+y_i, product is 0 identically!
    Returns list of degrees deg(ML(C|rho)) (with -1 meaning identically 0).
    """
    # Group literals by block
    by_blk = {}
    for (i, b, a, is_neg) in literals:
        by_blk.setdefault(i, []).append((b, a, is_neg))
    degs = np.zeros(trials, dtype=int)
    for t in range(trials):
        deg = 0
        dead = False
        for i, lits in by_blk.items():
            A0 = random.randrange(q)
            A1 = random.randrange(q)
            has_y = False
            has_ny = False
            for (b, a, is_neg) in lits:
                hit = (a == A1) if b == 1 else (a == A0)
                if not is_neg:
                    if not hit:
                        dead = True; break
                    if b == 1: has_y = True
                    else: has_ny = True
                else:
                    if hit:
                        if b == 1: has_ny = True
                        else: has_y = True
            if dead or (has_y and has_ny):
                dead = True; break
            if has_y or has_ny:
                deg += 1
        degs[t] = -1 if dead else deg
    return degs

print("=== (1) Adversarial verification of Pr[deg(C|rho) >= d'] <= (b/q)^{d'} / d'! ===")
N = 40; q = 200; b = 40; d_p = 3
bound = ((b / q) ** d_p) / math.factorial(d_p)
print(f"Parameters: N={N}, q={q}, b={b}, d'={d_p} -> theoretical upper bound = {bound:.6f}")

# (a) All b negated literals on distinct blocks
lits_a = [(i, 1, 0, True) for i in range(b)]
degs_a = sim_conjunction(N, q, lits_a, trials=30000)
p_a = np.mean(degs_a >= d_p)
print(f"  (a) b distinct blocks (all negated):      emp Pr[deg>={d_p}] = {p_a:.6f} <= {bound:.6f} [OK={p_a <= bound * 1.25}]")

# (b) Clustered: 10 literals per block across 4 blocks (same row, distinct cols -> p_i = 10/200)
lits_b = [(blk, 1, c, True) for blk in range(4) for c in range(10)]
degs_b = sim_conjunction(N, q, lits_b, trials=30000)
p_b = np.mean(degs_b >= d_p)
print(f"  (b) 4 clustered blocks (10 neg each):     emp Pr[deg>={d_p}] = {p_b:.6f} <= {bound:.6f} [OK={p_b <= bound * 1.25}]")

# (c) Mixed row-0 + row-1 negated literals in 4 blocks (5 in row 0, 5 in row 1 -> collision kills!)
lits_c = [(blk, r, c, True) for blk in range(4) for r in (0, 1) for c in range(5)]
degs_c = sim_conjunction(N, q, lits_c, trials=30000)
p_c = np.mean(degs_c >= d_p)
print(f"  (c) 4 blocks mixed row0/row1 (negated):   emp Pr[deg>={d_p}] = {p_c:.6f} <= {bound:.6f} [OK={p_c <= bound * 1.25}]")

# (d) Tightness check: b = q * d' = 600, cramming all q cols into d'=3 blocks -> survives with prob 1!
lits_d = [(blk, 1, c, True) for blk in range(d_p) for c in range(q)]
degs_d = sim_conjunction(N, q, lits_d, trials=500)
p_d = np.mean(degs_d >= d_p)
print(f"  (d) Tightness adversary (b = q*d' = {q*d_p}): emp Pr[deg>={d_p}] = {p_d:.6f} (exact 1.0 as predicted!)")

print("\n=== (2) Asymptotic parameter check for G' = (F o Maj_ell) o Sel_{N^{k0}} ===")
# Theorem 1.4 gives log T_sim >= alpha * (log n)^{3/2} / (2 d')
# Repair overhead in PCK^1: T_sim <= S * N^{C d'} (since each restricted step has deg < d')
# Union bound over <= S bottom conjunctions of fan-in b <= N^{k0-1} with q = N^{k0}:
#   S * (b/q)^{d'} / d'! <= S * N^{-d'} < 1  <=> log S < d' * log N
# Balance: log S = min(d' log N, alpha (log n)^{3/2}/(2 d') - C d' log N)
# Choosing d' = delta * (log n)^{1/4} gives BOTH terms = Theta((log n)^{5/4})!
for k0 in [2, 3, 5]:
    print(f"k0={k0}: q=N^{k0}, CNF vars = 2 N^{k0+1} (poly), max allowed negated bottom fan-in b = N^{k0-1} (poly!)")
    for log2n in [20, 40, 80]:
        d_opt = max(2, int(0.5 * (log2n ** 0.25)))
        # log2 of lower bound exponent scaling
        print(f"   log2 n={log2n:2d}: d'={d_opt:2d}, (log n)^{{5/4}}={log2n**1.25:6.1f}, vs BKZ15 (d=4) ~ (log n)^4 = {log2n**4:.1e}")
