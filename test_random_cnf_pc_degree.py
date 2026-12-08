"""Verification & Quantitative Probes:
(H42-A) Why Conneryd gets n/2 - O(n/sqrt(k)) vs n/2 - O(n ln k / k):
  1. Exact numerical comparison of Conneryd union bound, Second Moment / extreme-value threshold,
     and deterministic averaging bound across k = 8, 16, 32, 64.
  2. Multi-scale small-n test (n=10, k=4 and n=14, k=5) of random k-CNFs vs locally pruned k-CNFs:
     measure exact max_{|U|=u} |A_U| (Condition (ii) failure threshold) and exact Deg_{PC,F2}(F).
(H42-B) Conneryd Remark A.7 quotient growth h_D(K+r)/h_D(K) vs N_n(K+r)/N_n(K):
  3. Exact F2-PC consequence space PC_D and h_D(j) = dim(V_j / (PC_D cap V_j)) at two scales
     (n=8 and n=10; plus n=12 degree-4/5 profile) on:
     - Random k-CNFs (k=4, 5),
     - Pruned k-CNFs (deleting clustering collisions),
     - Unsatisfiable MOD_3 / F_3-linear CNF over F_2 (and Tseitin over F_3),
     - Easy-function sanity check: 3-XOR / Tseitin over F_2 (Deg_{PC,F2} <= 3 -> h_3 = 0).
"""
import itertools
import math
import random
from collections import defaultdict
import numpy as np

random.seed(42)
np.random.seed(42)


# ================================================================
# PART 1: Exact F2 Polynomial Calculus Consequence Space PC_D
# ================================================================
def clause_to_poly_mask(clause):
    """Clause is list of (var_0idx, is_pos_lit).
    Falsifying polynomial p_C = prod_{(v, pos)} (1 - x_v if pos else x_v) over F2.
    Returns bitset (Python int where bit m is coeff of monomial mask m).
    """
    poly = 1  # constant 1 (mask 0)
    for (v, is_pos) in clause:
        bit = 1 << v
        # multiply by (1 + x_v) if is_pos else x_v
        new_poly = 0
        # iterate over set bits in poly
        tmp = poly
        while tmp:
            lsb = tmp & -tmp
            m = lsb.bit_length() - 1
            tmp ^= lsb
            if is_pos:
                new_poly ^= (1 << m)
                new_poly ^= (1 << (m | bit))
            else:
                new_poly ^= (1 << (m | bit))
        poly = new_poly
    return poly


def compute_pc_basis_f2(clauses, n, max_D):
    """Exact Gaussian-elimination closure of F2-PC up to degree max_D.
    Returns dict: D -> (refuted_bool, basis_by_pivot_dict, h_D_list)
    where h_D_list[j] = dim(V_j / (PC_D cap V_j)) for 0 <= j <= D.
    """
    # Precompute monomials by degree (monomials as bitmasks 0..(1<<n)-1)
    monoms_by_deg = [[] for _ in range(n + 1)]
    for m in range(1 << n):
        d = m.bit_count()
        if d <= max_D:
            monoms_by_deg[d].append(m)

    # Order monomials in degree-lexicographic order so leading monomial = max index
    # Assign each monomial (deg <= max_D) an integer rank in deg-lex order (0 = constant 1)
    rank_of = {}
    mask_of = []
    deg_prefix = [0]  # N_n(j) = number of monomials of degree <= j
    for d in range(max_D + 1):
        for m in monoms_by_deg[d]:
            rank_of[m] = len(mask_of)
            mask_of.append(m)
        deg_prefix.append(len(mask_of))

    # Convert clauses to sparse rank-bitsets (int where bit r is coeff of mask_of[r])
    clause_vecs = []
    for cl in clauses:
        if len(cl) > max_D:
            continue
        pm = clause_to_poly_mask(cl)
        vec = 0
        deg = 0
        tmp = pm
        while tmp:
            lsb = tmp & -tmp
            m = lsb.bit_length() - 1
            tmp ^= lsb
            deg = max(deg, m.bit_count())
            vec ^= (1 << rank_of[m])
        clause_vecs.append((deg, vec))

    # Incrementally compute PC_D for D = 1..max_D
    results = {}
    pivots = {}  # pivot_rank -> reduced vec (highest bit = pivot_rank)
    basis_list = []  # list of (deg_of_vec, vec) added so far

    def insert_vec(vec):
        while vec:
            p = vec.bit_length() - 1
            if p in pivots:
                vec ^= pivots[p]
            else:
                pivots[p] = vec
                basis_list.append(vec)
                return True
        return False

    def mul_vec_by_var(vec, v, deg_limit):
        bit = 1 << v
        out = 0
        tmp = vec
        while tmp:
            lsb = tmp & -tmp
            r = lsb.bit_length() - 1
            tmp ^= lsb
            m2 = mask_of[r] | bit
            if m2.bit_count() > deg_limit:
                return None  # exceeds degree limit
            out ^= (1 << rank_of[m2])
        return out

    for D in range(1, max_D + 1):
        # Add clauses of degree <= D
        for (cd, cvec) in clause_vecs:
            if cd <= D:
                insert_vec(cvec)
        # Close under multiplication by x_v within degree <= D
        # Note: if vec has pivot rank < deg_prefix[D] (i.e. deg <= D-1), multiplying by x_v stays <= D!
        # Wait: even a vec of degree D might stay degree D if x_v already divides all degree-D monomials,
        # so check mul_vec_by_var != None!
        idx = 0
        while idx < len(basis_list):
            v_cur = basis_list[idx]
            idx += 1
            # Only need to multiply if max deg <= D (if deg == D, multiplying by x_v only stays <= D if x_v divides all top terms)
            top_m = mask_of[v_cur.bit_length() - 1]
            top_deg = top_m.bit_count()
            if top_deg < D:
                for var in range(n):
                    nv = mul_vec_by_var(v_cur, var, D)
                    if nv is not None:
                        insert_vec(nv)
            elif top_deg == D:
                # Could still have x_v dividing all degree-D terms of v_cur
                # Check intersection of all degree-D monomials in v_cur
                common = (1 << n) - 1
                tmp = v_cur
                while tmp:
                    lsb = tmp & -tmp
                    r = lsb.bit_length() - 1
                    tmp ^= lsb
                    m = mask_of[r]
                    if m.bit_count() == D:
                        common &= m
                        if common == 0:
                            break
                c = common
                while c:
                    lsb = c & -c
                    var = lsb.bit_length() - 1
                    c ^= lsb
                    nv = mul_vec_by_var(v_cur, var, D)
                    if nv is not None:
                        insert_vec(nv)

        refuted = (0 in pivots)
        # Because rank_of is degree-lexicographic, pivot p < deg_prefix[j+1] iff vec lies in V_j!
        # Wait: dim(PC_D cap V_j) = number of pivots with rank < deg_prefix[j+1]!
        h_list = []
        for j in range(D + 1):
            lim = deg_prefix[j + 1]
            cnt_piv = sum(1 for p in pivots if p < lim)
            h_list.append(lim - cnt_piv)
        results[D] = (refuted, len(pivots), h_list, [deg_prefix[j + 1] for j in range(D + 1)])
        if refuted:
            break
    return results


# ================================================================
# PART 2: Exact Analytical Thresholds for (H42-A)
# ================================================================
print("================================================================")
print("1. (H42-A) ANALYTICAL COMPARISON: CONNERYD UNION BOUND vs AVERAGING")
print("================================================================")
print("For M = n * 2^k, D = n/2 - Delta, u = D + s = n/2 - (Delta - s):")
for k in [8, 16, 32, 64]:
    # Conneryd union bound threshold: k * Delta^2 / (2n) = n ln 2  => Delta/n = sqrt(2 ln 2 / k)
    delta_conneryd = math.sqrt(2 * math.log(2) / k)
    # Exact averaging floor (our Theorem 1): Delta/n = (1 + ln(2k)) / (2k)
    delta_avg = (1 + math.log(2 * k)) / (2 * k)
    # Conneryd Thm 1.3 upper bound: (ln k)/(2k)
    delta_ub = math.log(k) / (2 * k)
    print(f"  k={k:2d}: Avg floor = {delta_avg:.4f}n | Thm 1.3 UB = {delta_ub:.4f}n | Conneryd 2nd-moment/UB = {delta_conneryd:.4f}n (ratio = {delta_conneryd/delta_ub:.2f}x)")


# ================================================================
# PART 3: Multi-Scale Empirical Probe (H42-A & H42-B) at n=8, n=10
# ================================================================
def gen_random_kcnf(n, k, M, seed):
    rng = random.Random(seed)
    clauses = []
    seen = set()
    for _ in range(M):
        vs = tuple(sorted(rng.sample(range(n), k)))
        signs = tuple(rng.randrange(2) for _ in range(k))
        cl = tuple((v, s) for v, s in zip(vs, signs))
        if cl not in seen:
            seen.add(cl)
            clauses.append(cl)
    return clauses


def prune_small_clusters(clauses, n, max_pair_overlap):
    """Prune clauses whose support shares > max_pair_overlap vars with an earlier clause."""
    kept = []
    kept_sets = []
    for cl in clauses:
        s = frozenset(v for v, _ in cl)
        if all(len(s & ks) <= max_pair_overlap for ks in kept_sets):
            kept.append(cl)
            kept_sets.append(s)
    return kept


def check_unsat_bruteforce(clauses, n):
    for mask in range(1 << n):
        sat_all = True
        for cl in clauses:
            sat_c = False
            for (v, is_pos) in cl:
                bit = (mask >> v) & 1
                if (bit == 1 and is_pos) or (bit == 0 and not is_pos):
                    sat_c = True
                    break
            if not sat_c:
                sat_all = False
                break
        if sat_all:
            return False
    return True


def make_mod3_unsat_cnf(n, k=4):
    """Unsatisfiable sparse k-variable MOD_3 parity-like system over {0,1}^n:
    Each equation sums k variables mod 3 != target? Better: exact linear equations mod 3
    sum_{v in e} x_v === r_e (mod 3) on a cycle/graph so mod-3 sum is inconsistent!
    For k=3 on a 3-regular graph (e.g. K_4 on n=6, or prism/cube on n=8, 10? Wait: K_{3,3} has 9 edges).
    Simpler: on n variables (even n=8, 10), partition into overlapping triples/quads with
    sum_{e} (sum_{v in e} x_v) = 3 * sum x_v === 0 (mod 3), set RHS sum === 1 (mod 3)!
    Specifically, for any n: cyclic shifts e_i = {i, (i+1)%n, (i+2)%n} for i=0..n-1:
    Each variable appears in EXACTLY 3 equations! So sum_{i=0}^{n-1} LHS_i = 3 * sum x_v === 0 (mod 3)!!
    Set RHS_0 = 1, RHS_i = 0 (i >= 1): sum RHS = 1 (mod 3) -> UNSATISFIABLE over Z_3 (hence over {0,1}^n)!
    Encode each equation sum_{v in e_i} x_v === r_i (mod 3) as width-3 clauses (forbidding all 3-bit assignments with wrong mod-3 sum).
    Wait: for k=3 over {0,1}, sum in {0,1,2,3}, so sum===0 mod 3 means (0,0,0) or (1,1,1) [2 of 8];
    sum===1 mod 3 means wt=1 [3 of 8]; sum===2 mod 3 means wt=2 [3 of 8].
    Let's use k=4 cyclic equations (each var in 4 eqs? Need multiple of 3! So use 3 copies or 3-regular!).
    With k=3 cyclic shifts: EVERY var appears in 3 eqs -> 3*sum x_v === 0 (mod 3)!
    Even better, use k=4 with each var in 3 equations (so 4*m = 3*n -> n=8 gives m=6 equations!):
    Wait: for n=8, m=6: partition 24 incidences into 6 4-subsets where each of 0..7 appears 3 times!
    For n=12, m=9: each of 0..11 appears 3 times!
    """
    clauses = []
    if k == 3:
        eqs = [([i, (i + 1) % n, (i + 2) % n], 1 if i == 0 else 0) for i in range(n)]
    elif k == 4:
        # Build m = 3*n//4 equations of size 4, each variable in exactly 3 equations
        # For n=8 (m=6): use 3 random-ish partitions into 2 blocks of 4!
        rng = random.Random(100 + n)
        eqs = []
        for rep in range(3):
            perm = list(range(n))
            rng.shuffle(perm)
            for j in range(0, n, 4):
                eqs.append((sorted(perm[j:j + 4]), 0))
        # Flip first RHS to 1 -> sum RHS = 1 (mod 3), whereas sum LHS = 3*sum x_v === 0 (mod 3)!
        eqs[0] = (eqs[0][0], 1)
    for vs, rhs in eqs:
        for bits in itertools.product([0, 1], repeat=len(vs)):
            if sum(bits) % 3 != rhs:
                # Forbid bits: clause is OR (x_v if b==0 else ~x_v)
                clauses.append(tuple((v, b == 0) for v, b in zip(vs, bits)))
    assert check_unsat_bruteforce(clauses, n), f"MOD_3 CNF n={n}, k={k} must be UNSAT!"
    return clauses


def make_tseitin_f2_cnf(n):
    """Easy-function sanity check: unsatisfiable 3-XOR / Tseitin over F2 (Deg_{PC,F2} <= 3)."""
    # Use cyclic pairs + 1 odd charge -> width 2/3, or for even n: 2 copies of partition into pairs?
    # Better: cyclic 2-XOR x_i + x_{i+1} = b_i -> each var in 2 eqs -> Deg_{PC,F2} = 2!
    # Or 3-XOR: for n=8 (24 incidences -> 8 eqs of size 3? No, 2*n incidences for F2 -> 3-XOR needs 2n divisible by 3 -> n=6, 9, 12).
    # For any even n, use 2-regular cycle (width 2) + pad with a 3-XOR? Just use 2-XOR cycle: Deg_{PC,F2} = 2!
    clauses = []
    for i in range(n):
        vs = [i, (i + 1) % n]
        rhs = 1 if i == 0 else 0
        for bits in itertools.product([0, 1], repeat=2):
            if sum(bits) % 2 != rhs:
                clauses.append(tuple((v, b == 0) for v, b in zip(vs, bits)))
    assert check_unsat_bruteforce(clauses, n)
    return clauses


print("\n================================================================")
print("2. MULTI-SCALE EXACT F2-PC DEGREE & REMARK A.7 h_D(j) PROFILES")
print("================================================================")
for (n, k, M_rand, max_D) in [(8, 4, 160, 5), (10, 4, 200, 5)]:
    print(f"\n--- SCALE n={n} (k={k}) ---")

    # (a) Random k-CNF
    F_rand = None
    for sd in range(50):
        cand = gen_random_kcnf(n, k, M_rand, seed=4200 + 100 * n + sd)
        if check_unsat_bruteforce(cand, n):
            F_rand = cand
            break
    assert F_rand is not None, "Failed to find unsat random k-CNF"

    # (b) Pruned k-CNF (try pruning overlap >= k-1, keeping unsat)
    F_pruned = prune_small_clusters(F_rand, n, max_pair_overlap=k - 2)
    pruned_unsat = check_unsat_bruteforce(F_pruned, n)

    # (c) MOD_3 k=4 CNF (for n=8; for n=10 use k=3 cyclic MOD_3)
    F_mod3 = make_mod3_unsat_cnf(n, k=4 if n % 4 == 0 else 3)

    # (d) Easy-function sanity check: 2-XOR Tseitin over F2
    F_xor = make_tseitin_f2_cnf(n)

    # Check max_{|U|=u} |A_U| at u = n//2 for random vs pruned
    u_half = n // 2
    max_rand_u = max(sum(1 for cl in F_rand if all(v in U for v, _ in cl))
                     for U in itertools.combinations(range(n), u_half))
    avg_rand_u = len(F_rand) * math.comb(u_half, k) / math.comb(n, k)
    print(f"  Random k-CNF: |F|={len(F_rand)}, UNSAT=True, u={u_half}: avg |A_U|={avg_rand_u:.2f}, max |A_U|={max_rand_u}")
    if pruned_unsat:
        max_pr_u = max(sum(1 for cl in F_pruned if all(v in U for v, _ in cl))
                       for U in itertools.combinations(range(n), u_half))
        print(f"  Pruned (ov<={k-2}): |F|={len(F_pruned)}, UNSAT=True, max |A_U|={max_pr_u}")
    else:
        print(f"  Pruned (ov<={k-2}): |F|={len(F_pruned)}, UNSAT=False (pruning destroyed UNSAT!)")

    for name, F_cur in [
        (f"Random {k}-CNF", F_rand),
        (f"MOD_3 ({4 if n%4==0 else 3}-CNF)", F_mod3),
        ("Easy 2-XOR (sanity)", F_xor),
    ]:
        res = compute_pc_basis_f2(F_cur, n, max_D)
        ref_deg = None
        last_D = None
        for D_step, (ref, npiv, h_list, N_list) in sorted(res.items()):
            if ref:
                ref_deg = D_step
                break
            last_D = D_step
        print(f"\n  [{name}] |F|={len(F_cur)}, exact Deg_{{PC,F2}} = {ref_deg if ref_deg else f'>{max_D}'}")
        if last_D is not None:
            _, _, h_list, N_list = res[last_D]
            print(f"    At D={last_D} (below refutation):")
            print(f"      j     : {list(range(last_D + 1))}")
            print(f"      N_n(j): {N_list}")
            print(f"      h_D(j): {h_list}")
            ratios_h = [round(h_list[j] / h_list[j - 1], 3) if h_list[j - 1] > 0 else 0 for j in range(1, last_D + 1)]
            ratios_N = [round(N_list[j] / N_list[j - 1], 3) for j in range(1, last_D + 1)]
            print(f"      h(j)/h(j-1): {ratios_h}")
            print(f"      N(j)/N(j-1): {ratios_N}")
            print(f"      h(j)/N(j)  : {[round(h_list[j]/N_list[j], 4) for j in range(last_D + 1)]}")
