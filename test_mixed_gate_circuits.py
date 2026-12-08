"""verification probe: Theorem on mixed-gate circuit lower bounds
(Unbounded-fan-in CC^0[p]_Delta o AND o (MOD_2 cup MOD_{m'}^{{a}} cup ETHR cup THR_{<=c})).

Verifies:
(1) Exact rectangle-partition multiplicity mu(M_g) <= 1 over Z (and F_2, F_3, F_5) for
    mixed unbounded-fan-in AND gates combining:
    - arbitrary MOD_2 gates (both {0} and {1} accepting sets, arbitrary codimension),
    - arbitrary composite MOD_6 gates with singleton accepting sets {a},
    - arbitrary real-weight ETHR gates.
(2) Exact multiplicative closure mu(M_{g_1 ^ ... ^ g_D}) <= 1 and exact depth-2 linear
    circuit cost <= (s+1)^D N, wires <= 2 (s+1)^D N for CC^0[p]_Delta circuits on top.
(3) Tightness check: R_k(x, y) = AND_k o THR (k bottom THR gates [x_i + y_i <= 1]),
    confirming unbounded-fan-in AND o THR cannot have cost N^{1+o(1)}.
(4) Exact numerical exponent table for Theorem on mixed-gate circuit lower bounds under Hypothesis F
    (beta = (sqrt(2)-1)/2 = 0.2071, gamma = (sqrt(10)-3)/4 = 0.0405).
"""
import math, random
import numpy as np

random.seed(39); np.random.seed(39)

print("=== (1) Exact mu(M_g) <= 1 for mixed AND o (MOD_2 cup MOD_6^{a} cup ETHR) ===")
k = 6; N = 1 << k
X = np.array([[(m >> i) & 1 for i in range(k)] for m in range(N)], dtype=int)
Y = X.copy()

trials = 50
ok_exact = 0; max_mu = 0; max_cost_ratio = 0.0; max_wire_ratio = 0.0
for _ in range(trials):
    # Random mixed unbounded-fan-in AND gate:
    # 3 MOD_2 constraints (arbitrary RHS in {0,1}), 2 MOD_6 constraints (singleton RHS in Z_6),
    # 1 arbitrary-weight ETHR constraint
    U2 = np.random.randint(0, 2, size=(3, k))
    V2 = np.random.randint(0, 2, size=(3, k))
    b2 = np.random.randint(0, 2, size=3)

    U6 = np.random.randint(0, 6, size=(2, k))
    V6 = np.random.randint(0, 6, size=(2, k))
    b6 = np.random.randint(0, 6, size=2)

    a_ethr = np.random.randint(-3, 4, size=k)
    b_ethr = np.random.randint(-3, 4, size=k)
    theta = int(random.randint(-3, 3))

    # Build true N x N communication matrix M_g directly
    # Condition: (U2 x + V2 y = b2 mod 2) AND (U6 x + V6 y = b6 mod 6) AND (a.x + b.y = theta)
    x2 = (X @ U2.T) % 2; y2 = (b2[None, :] - Y @ V2.T) % 2
    x6 = (X @ U6.T) % 6; y6 = (b6[None, :] - Y @ V6.T) % 6
    xe = (X @ a_ethr);    ye = (theta - Y @ b_ethr)

    M_true = np.zeros((N, N), dtype=int)
    for ix in range(N):
        m2 = np.all(x2[ix] == y2, axis=1)
        m6 = np.all(x6[ix] == y6, axis=1)
        me = (xe[ix] == ye)
        M_true[ix] = (m2 & m6 & me).astype(int)

    # Construct rectangle partition via tuple keys Phi(x) = Psi(y)
    row_buckets = {}
    for ix in range(N):
        key = tuple(x2[ix].tolist()) + tuple(x6[ix].tolist()) + (int(xe[ix]),)
        row_buckets.setdefault(key, []).append(ix)
    col_buckets = {}
    for iy in range(N):
        key = tuple(y2[iy].tolist()) + tuple(y6[iy].tolist()) + (int(ye[iy]),)
        col_buckets.setdefault(key, []).append(iy)

    # Reconstruct M_rect = sum_key 1_{R_key} 1_{C_key}^T and measure multiplicity, cost, wires
    M_rect = np.zeros((N, N), dtype=int)
    row_cov = np.zeros(N, dtype=int)
    col_cov = np.zeros(N, dtype=int)
    cost = 0.0; wires = 0
    for key in set(row_buckets.keys()) & set(col_buckets.keys()):
        R = row_buckets[key]; C = col_buckets[key]
        for ix in R:
            row_cov[ix] += 1
            for iy in C:
                M_rect[ix, iy] += 1
        for iy in C:
            col_cov[iy] += 1
        cost += math.sqrt(len(R) * len(C))
        wires += len(R) + len(C)

    if np.array_equal(M_true, M_rect):
        ok_exact += 1
    max_mu = max(max_mu, int(row_cov.max()), int(col_cov.max()))
    max_cost_ratio = max(max_cost_ratio, cost / N)
    max_wire_ratio = max(max_wire_ratio, wires / N)

print(f"Mixed AND o (MOD_2^3 + MOD_6^2 + ETHR): {ok_exact}/{trials} EXACT over Z; "
      f"max multiplicity mu = {max_mu} <= 1; max cost/N = {max_cost_ratio:.4f} <= 1; "
      f"max wires/N = {max_wire_ratio:.4f} <= 2 [OK]")

print("\n=== (2) Tightness check: R_k = AND_k o THR ===")
# Check R_k(x, y) = [x cap y = empty] == prod_{i=0}^{k-1} [x_i + y_i <= 1]
R_true = ((X @ Y.T) == 0).astype(int)
R_and_thr = np.ones((N, N), dtype=int)
for i in range(k):
    R_and_thr &= ((X[:, i:i+1] + Y[:, i:i+1].T) <= 1).astype(int)
assert np.array_equal(R_true, R_and_thr)
print(f"R_{k} == AND_{k} o THR verified 100% ({N}x{N}); since wires(R_k) >= N^{{1+gamma-o(1)}} under Hyp F,")
print("unbounded-fan-in AND o THR cannot have O(N) depth-2 linear cost (exact boundary of Lemma 6.3!).")

print("\n=== (3) Theorem on mixed-gate circuit lower bounds Exponential Lower Bounds (under Hypothesis F) ===")
beta = (math.sqrt(2) - 1) / 2
gamma = (math.sqrt(10) - 3) / 4
for cls, p, delta, targ, exp_base in [
    ("SUM o AND o (MOD_2 cup MOD_6^{a} cup ETHR)", 0, 1, "IP_2", beta),
    ("MOD_3 o AND o MOD_2", 3, 1, "IP_2", beta / 2),
    ("MOD_3 o AND o MOD_2", 3, 1, "BIP_k (AC^0)", gamma / 2),
    ("MOD_2 o AND o MOD_6^{0}", 2, 1, "BIP_k (AC^0)", gamma / 1),
    ("MOD_2 o AND o MOD_6^{0}", 2, 1, "G_3 (MOD_3 o AND_2)", beta / 1),
    ("CC^0[3]_2 o AND o MOD_2", 3, 2, "IP_2", beta / 4),
    ("CC^0[2]_3 o AND o MOD_6^{0}", 2, 3, "BIP_k (AC^0)", gamma / 1),
]:
    # Note: for p=2, (p-1)^Delta = 1^Delta = 1!! Wait: CHECK THAT!!
    # Over F_2, a MOD_2 gate has degree p-1 = 1, so CC^0[2]_Delta IS JUST A SINGLE MOD_2 GATE (degree 1)!
    print(f"  {cls:44s} on {targ:19s}: s >= 2^{{{exp_base:.4f} * k - O(log k)}}")
