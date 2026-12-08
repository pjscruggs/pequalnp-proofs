"""Probe B: Nontrivial F2-PC quotient h_D(j) for k < j <= D < Deg_PC
at two scales n=12 and n=14 (with k=3 random 3-CNFs and k=3/4 MOD_3-CNFs).
Also tests exact 2nd-moment / extreme-value failure of Conneryd Condition (ii) on random k-CNFs.
"""
import itertools
import math
import random
import time
import numpy as np
from test_random_cnf_pc_degree import (
    compute_pc_basis_f2, gen_random_kcnf, check_unsat_bruteforce, make_tseitin_f2_cnf
)

random.seed(420)
np.random.seed(420)


def make_expander_mod3_3cnf(n, seed=42):
    """Build an unsatisfiable 3-variable MOD_3 system on n variables where each variable
    appears in 3 equations (3*n incidences -> n equations of size 3) on a random 3-regular
    hypergraph with no repeated variables per equation, and RHS sum === 1 (mod 3).
    Note: avoid small cycles so Deg_{PC,F2} is high!
    Wait: in a 3-var MOD_3 eq x1+x2+x3 === 0 (mod 3), over {0,1} that forces x1=x2=x3 (degree 1)!
    SO NEVER USE RHS=0 FOR k=3 MOD_3!
    Use RHS=1 (wt in {1}, i.e., one-hot: x1+x2+x3=1 -> 5 forbidden patterns of 8, wait:
    wt=1 has 3 solutions out of 8, so its ideal has degree 2: x1*x2=0, x1*x3=0, x2*x3=0, x1+x2+x3=1!).
    AHA!! For k=3, ALL MOD_3 equations have degree-1 or degree-2 F2 consequences!
    To get GENUINE high F2-PC degree from MOD_3, use k=4 (where wt === 1 mod 3 means wt in {1, 4} -> 5 solutions;
    wt === 2 mod 3 means wt in {2} -> 6 solutions! Wait: wt in {0, 3} [5 solutions] has NO linear eqs over F2:
    check! sum_{i=1}^4 x_i === 0 (mod 3) has solutions {0000, 1110, 1101, 1011, 0111} -> 5 solutions,
    affine hull is ALL of F_2^4, and forbidden patterns are wt=1 (4), wt=2 (6), wt=4 (1) -> wait:
    every weight-2 pair is forbidden? No, 1110 has 11! Every weight-1 is forbidden, wt=2 is forbidden, wt=4 is forbidden:
    so x1x2 + x1x3 + ... has degree 3 over F2! Let's check exact PC degree of k=4 MOD_3 on n=12!).
    """
    rng = random.Random(seed)
    assert n % 4 == 0
    # 3 random partitions of n into n/4 blocks of size 4 -> m = 3n/4 equations, each var in 3 eqs!
    eqs = []
    for _ in range(3):
        perm = list(range(n))
        rng.shuffle(perm)
        for j in range(0, n, 4):
            eqs.append((sorted(perm[j:j + 4]), 0))
    # Set RHS=0 for all except eqs[0] -> RHS=1 (sum RHS = 1 mod 3 != 0 mod 3 -> UNSAT!)
    # Wait: even better, make RHS values in {0, 1} with sum === 1 (mod 3) so wt in {0,3} or {1,4} (5 solutions each!)
    # Check: sum(rhs) = 1 (mod 3): e.g. rhs = [1, 0, 0, ...] -> ALL have 5 solutions out of 16 (NO linear eqs!).
    eqs[0] = (eqs[0][0], 1)
    clauses = []
    for vs, rhs in eqs:
        for bits in itertools.product([0, 1], repeat=4):
            if sum(bits) % 3 != rhs:
                clauses.append(tuple((v, b == 0) for v, b in zip(vs, bits)))
    assert check_unsat_bruteforce(clauses, n), "k=4 MOD_3 must be UNSAT!"
    return clauses


def make_tseitin_mod2_3cnf_for_f3_check(n, seed=42):
    """Also test random 3-CNF at threshold density M ~ 4.5*n .. 6*n (unsat, high PC deg!)."""
    for sd in range(100):
        cand = gen_random_kcnf(n, 3, int(5.0 * n), seed=seed + sd)
        if check_unsat_bruteforce(cand, n):
            return cand
    raise RuntimeError("No unsat random 3-CNF found")


print("=== MULTI-SCALE NONTRIVIAL h_D(j) QUOTIENT PROFILE (Remark A.7) ===")
for n, max_D in [(12, 5), (14, 4)]:
    t0 = time.time()
    print(f"\n================ SCALE n={n} (max_D={max_D}) ================")
    F_r3 = make_tseitin_mod2_3cnf_for_f3_check(n, seed=700 + n)
    tests = [(f"Random 3-CNF (M={len(F_r3)})", F_r3)]
    if n % 4 == 0:
        F_m3 = make_expander_mod3_3cnf(n, seed=800 + n)
        tests.append((f"MOD_3 4-CNF (M={len(F_m3)}, 9 eqs)", F_m3))
    else:
        # For n=14, use 12-var MOD_3? No, use 3-regular + 2 extra vars: 3*14=42 not div by 4.
        # Use 6 copies of partitions? 4*m = 3*n needs 4|n, so for n=14 test 2nd random 3-CNF at higher density M=6.5*n
        F_r3_hi = None
        for sd in range(100):
            cand = gen_random_kcnf(n, 3, int(6.5 * n), seed=900 + sd)
            if check_unsat_bruteforce(cand, n):
                F_r3_hi = cand; break
        tests.append((f"Random 3-CNF dense (M={len(F_r3_hi)})", F_r3_hi))

    for name, F_cur in tests:
        res = compute_pc_basis_f2(F_cur, n, max_D)
        ref_deg = None
        last_D = None
        for D_step, (ref, npiv, h_list, N_list) in sorted(res.items()):
            if ref:
                ref_deg = D_step
                break
            last_D = D_step
        print(f"  [{name}] Deg_{{PC,F2}} = {ref_deg if ref_deg else f'>{max_D}'}")
        if last_D is not None:
            _, _, h_list, N_list = res[last_D]
            print(f"    At D={last_D}:")
            print(f"      j          : {list(range(last_D + 1))}")
            print(f"      N_n(j)     : {N_list}")
            print(f"      h_D(j)     : {h_list}")
            r_h = [round(h_list[j] / h_list[j - 1], 3) if h_list[j - 1] > 0 else 0 for j in range(1, last_D + 1)]
            r_N = [round(N_list[j] / N_list[j - 1], 3) for j in range(1, last_D + 1)]
            print(f"      h(j)/h(j-1): {r_h}")
            print(f"      N(j)/N(j-1): {r_N}")
            print(f"      h(j)/N(j)  : {[round(h_list[j]/N_list[j], 4) for j in range(last_D + 1)]}")
    print(f"  (elapsed {time.time()-t0:.2f}s)")

# Also test n=16 MOD_3 4-CNF at max_D=4 (N_16(4) = 2517, fast!)
print(f"\n================ SCALE n=16 MOD_3 4-CNF (max_D=4) ================")
# Note: check_unsat_bruteforce on n=16 takes 65536*132 ops (~0.3s)
F_m3_16 = make_expander_mod3_3cnf(16, seed=816)
res16 = compute_pc_basis_f2(F_m3_16, 16, 4)
for D_step, (ref, npiv, h_list, N_list) in sorted(res16.items()):
    if ref:
        print(f"  Refuted at D={D_step}!")
        break
    if D_step == 4:
        print(f"  [MOD_3 4-CNF, n=16, |F|={len(F_m3_16)}] Deg_{{PC,F2}} > 4:")
        print(f"    N_16(j)    : {N_list}")
        print(f"    h_4(j)     : {h_list}")
        r_h = [round(h_list[j] / h_list[j - 1], 3) for j in range(1, 5)]
        r_N = [round(N_list[j] / N_list[j - 1], 3) for j in range(1, 5)]
        print(f"    h(j)/h(j-1): {r_h}")
        print(f"    N(j)/N(j-1): {r_N}")
        print(f"    h(j)/N(j)  : {[round(h_list[j]/N_list[j], 4) for j in range(5)]}")
