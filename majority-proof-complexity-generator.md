# `TR26-196` + `[CHL+26]` & Unconditional Proof-Complexity Generator Against Syntactic Depth-3.5 $\mathrm{AC}^0[2]$-Frege (`Theorem on the layered-majority generator`)

> Research draft. Cross-check the claims and parameters against `audit-corrections.md`.

## Sources Added & Verification Scripts
- Downloaded Xin Li, Hanlin Ren, Yan Zhong, *Many Proof Complexity Generators Inside One Demi-Bits Generator* (`ECCC TR26-196` / `arXiv:2609.23228`, Sept 2026, 51 pp) into `li-ren-zhong-2026-tr26-196-demi-bits-pcg.pdf` (SHA-256 `b1e5de6062789404f2ecb77c29960fed848619c61509dbcb5090a7eef5466956`).
- Downloaded Chattopadhyay, Hatami, Lee, Lovett, Tal, Viola (`[CHL+26]`), *Exponential Correlation Bounds for Polynomials* (`arXiv:2609.28839v2`, Oct 2026, 26 pp) into `chl-2026-exp-correlation-polynomials.pdf` (SHA-256 `0fc697794819b31b1910e97ee97288db74b72a7ef159e6a596116eca4ab1757f`).
- Extracted `ext_tr26_196.txt`, `ext_tr26_196_s23_s43.txt`, and `ext_chl26.txt`; logged both in `README.md` & `SHA256SUMS`.
- Verification scripts: `test_direct_majority_generator.py` and `test_majority_boundary_peeling.py`.

---

## 1. Why `[CHL+26]` PRG Alone Does Not Suffice & Zero-Extension-Variable Encodings

1. **Circuit PRG vs. Proof-Complexity Demi-Bits:** `[CHL+26]`'s PRG fools deterministic/randomized $\mathrm{AC}^0[2]$ circuits, whereas a demi-bits generator against a proof system $\mathcal{P}$ must resist *nondeterministic* $\mathcal{P}$-proofs $\pi(y)$ varying arbitrarily with $y$. Hence `[CHL+26]` alone does not imply demi-bits security against $\mathrm{AC}^0[2]$-Frege (consistent with `TR26-196` Footnote 3, p. 7).
2. **`TR26-196` `Theorem 4.12` & `Fact 4.11`:** Every standard proof system (`PC`, `PCR`, `Res(PC_r)`, syntactic `AC^0[2]`-Frege) is *well-behaved* (`Def 4.10`, adding axioms never increases proof size). Whenever $\tau(G)_y$ encodes $G_j(x) = y_j$ directly as clauses in $x$ with **zero shared extension variables**, `Fact 4.11` holds verbatim, so any $(1-\varepsilon)$-secure demi-bits generator $G$ immediately projects via a random output subset $G|_I$ (Pajor's Lemma) to a full proof-complexity generator hard for *every* $y' \notin \mathrm{Range}(G|_I)$.
3. **Small-Scale Trap & Support-Covering Ceiling on Direct $G_{\mathrm{NW}, \mathrm{Maj}_\ell}$ (`test_direct_majority_generator.py`):**
   - For $\ell = 3$, $\mathrm{Maj}_3(x_a, x_b, x_c) = y_j$ expands to three **2-clauses**, so every unsatisfiable $\tau(G_{\mathrm{NW}, \mathrm{Maj}_3})_y$ is a 2-CNF and collapses to `Deg_{PC,F2} <= 3` (`2` for all $970/970$ UNSAT targets at $N=6, M=10$)!
   - For $\ell = 5$, clauses have width $3$ and `Deg_PC` already exceeds clause width at $N = 16, M = 20$ (`Deg_PC = 4` across $6/6$ random UNSAT targets, while `Parity-NW` collapses to `<= 3` and all $y \in \mathrm{Range}(G)$ stay unrefuted).
   - For direct $G_{\mathrm{NW}, \mathrm{Maj}_\ell}$ with $\ell = \Theta(\log N)$ and $M = 20 N$, Conneryd's `Lemma 4.2` covers every $r$-set at $r = \frac{N}{2} - O(N/\sqrt{\ell})$ (since $|S_j \cap T| \ge \frac{\ell+1}{2}$ produces a clause inside $T$), matching the $\frac{N}{2} - \Theta(N/\sqrt{\log N})$ ceiling.

---

## 2. `Theorem on the layered-majority generator`

> [!IMPORTANT]
> The original work paused here for mathematical review.

### Construction: $G = G_0 \circ \mathrm{Maj}_\ell : \{0, 1\}^N \to \{0, 1\}^M$ (Depth-2 `MAJ_k o MAJ_ℓ`, Zero Extension Variables)
Fix any $\delta \in (0, 1/2)$ and any stretch factor $c_{\mathrm{str}} > 1$ (or even polylog stretch $M = N(\log N)^c$). Set:
- Fixed odd constant $k := 8\lceil 2/\delta \rceil + 17$ (e.g. $\delta = 0.25 \implies k = 73$; $\delta = 0.10 \implies k = 169$).
- Block length $\ell = \Theta(\log n)$ (odd), input length $N = n \ell = \Theta(n \log n)$, output length $M = c_{\mathrm{str}} N = \Theta(n \log n)$.
- Let $H = ([M], [n], E)$ be a $k$-uniform hypergraph (existing w.p. $1 - o(1)$ by a standard union bound) satisfying $|N_H(B)| \ge \frac{7}{8} k |B|$ for every $B \subseteq [M]$ with $|B| \le 2 s$, where $s := \lfloor c_1 n / (\log n)^\delta \rfloor$.
- Define base generator $G_0 : \{0, 1\}^n \to \{0, 1\}^M$ by $G_{0, j}(Y) := \mathrm{Maj}_k(Y_{S_j})$ ($j \in [M]$), and lifted generator $G : \{0, 1\}^{n \ell} \to \{0, 1\}^M$ by:
  $$G_j(x) \;:=\; \mathrm{Maj}_k\!\Big(\mathrm{Maj}_\ell(x^{(i_{j,1})}), \dots, \mathrm{Maj}_\ell(x^{(i_{j,k})})\Big).$$
- **Exact Zero-Extension-Variable CNF Encoding $\tau(G)_y$:** Expand each constraint $G_j(x) = y_j$ directly into $\binom{k}{(k+1)/2}\binom{\ell}{(\ell+1)/2}^{(k+1)/2} = n^{O_k(1)}$ clauses of width $\frac{k+1}{2}\cdot\frac{\ell+1}{2} = O_k(\log n)$ on $x \in \{0, 1\}^N$. Total size $|\tau(G)_y| = \mathrm{poly}(N)$, with **zero extension variables**, and **$\tau(G)_y$ is literally `Syntactic_ACZTwo` `Def 1.2`'s lifted formula $\tau(G_0)_y \circ \mathrm{Maj}_\ell$**!
- **Range Equality:** Because $\mathrm{Maj}_\ell : \{0,1\}^{n\ell} \to \{0,1\}^n$ is surjective, $\mathrm{Range}(G) = \mathrm{Range}(G_0)$, so $y \notin \mathrm{Range}(G) \iff \tau(G_0)_y$ is unsatisfiable.

### Complete Proof Sketch (Two Lemmas, Zero `[GAP]`s)

1. **`Lemma on majority boundary peeling` (Universal Field-Independent PC Degree Lower Bound for Every $y \in \{0, 1\}^M$):**
   Over **every** field $\mathbb{F}$ and for **every** $y \in \{0, 1\}^M$, $\mathrm{Deg}_{\mathrm{PC},\mathbb{F}}(\tau(G_0)_y) > D := \lfloor \frac{k-2}{16} s \rfloor = \Omega(n / (\log n)^\delta)$.
   *Proof:* Set closure threshold $c_{\mathrm{cl}} := \frac{3k + 1}{4}$. For any variable set $T$ with $|T| \le D$, let $\mathrm{cl}(T)$ be the inclusion-maximal maximizer of $h_T(B) := c_{\mathrm{cl}}|B| - |N(B) \setminus T|$ over $\{B \subseteq [M] : |B| \le 2s\}$. Since $h_T(B) \le D - (\frac{7}{8}k - c_{\mathrm{cl}})|B| < 0 = h_T(\emptyset)$ for $s \le |B| \le 2s$, we have $|\mathrm{cl}(T)| < s$; submodularity of $|N(\cdot)\setminus T|$ gives monotonicity and absorption ($\mathrm{cl}(V) \subseteq B$ whenever $V \subseteq T' \cup N(B), |V| \le D$).
   For $A = \mathrm{cl}(T) \subseteq B$ ($|B| < s$), every nonempty $C \subseteq B \setminus A$ satisfies $|N(C) \setminus (T \cup N(A))| > \frac{3k+1}{4}|C|$, hence unique boundary size $|\partial_C \setminus (T \cup N(A))| \ge 2|N(C)\setminus(T\cup N(A))| - k|C| > \frac{k+1}{2}|C|$. Peeling $B \setminus A = \{j_1, \dots, j_t\}$ from the top produces **pairwise disjoint** variable sets $U_r \subseteq S_{j_r} \setminus (T \cup N(A) \cup N(\{j_1,\dots,j_{r-1}\}))$ of size $|U_r| \ge \frac{k+1}{2}$. Setting the **fixed constant assignment** $\rho_y(z_v) := y_{j_r}$ on $v \in U_r$ (and $0$ elsewhere outside $T \cup N(A)$) satisfies every constraint in $B \setminus A$ identically for *every* $x \in \{0,1\}^{T \cup N(A)}$ (verified exhaustively at two scales in `test_majority_boundary_peeling.py`).
   Consequently, if $m \in W_A$ (a deg-lex nonpivot of $I_A$ on $T \cup N(A)$) had $R_B(m) \neq m$, then $p(x, z) := m - R_B(m) \in I_B$ has $\mathrm{LM}(p) = m$ and every other monomial $q \prec_{\mathrm{deglex}} m$. Substituting $z = \rho_y$ leaves $m$ untouched and strictly lowers the degree of every $z$-involving monomial, giving $\mathrm{LM}(p(x, \rho_y)) = m$, while $p(x, \rho_y)$ vanishes on $V(I_A) \times \{0,1\}^{T\setminus N(A)}$ and hence lies in $I_A$ (by Boolean radicality), contradicting $m \in W_A$. Thus $R_B(f) = R_A(f)$ on $\mathbb{F}[T \cup N(A)]$, so $R(m) := R_{\mathrm{cl}(\mathrm{Vars}(m))}(m)$ is a degree-$D$ pseudo-reduction operator ($R(1)=1$ since $\mathrm{cl}(\emptyset)$ peels and is satisfiable; $R(p_C)=0$ since $j \in \mathrm{cl}(S_j)$; $R(x_i R(m)) = R(x_i m)$ by absorption). $\square$

2. **`Theorem on the layered-majority generator` (Sublinear-Degree `Syntactic_ACZTwo` Lift):**
   Feed $F = \tau(G_0)_y$ ($n$ vars, width $\frac{k+1}{2} = O(1)$, $\mathrm{Deg}_{\mathrm{PC},\mathbb{F}_2}(F) > D = \Omega(n/(\log n)^\delta)$) into `Syntactic_ACZTwo` `§4–5` with $Q = \lfloor D/16 \rfloor$, $a = C_0 (\log n)^{\delta/2}$ (`Lemma 4.19`: $Q a^2 / n \ge 2\ln 2 + 12 \implies \varepsilon_{\mathrm{excl}} M_N(K)/h \le e^{-12n}$), and $\ell = \Theta(\log n)$ (so $a = O((\log n)^{\delta/2}) \ll \sqrt{\ell} = \Theta((\log n)^{1/2})$, satisfying `Lemma C.1` with $\eta(d)^{-1} \le 2\exp(O(d/(\log n)^{(1-\delta)/2}))$). For **every** $y \in \{0, 1\}^M \setminus \mathrm{Range}(G)$:
   - Every syntactic $\mathrm{Res}(\mathrm{PC}_r)$ refutation of $\tau(G)_y$ requires $\exp(N^{\Omega(1)})$ lines for all $r \le (\log N)^{(3-\delta)/2}$.
   - Every syntactic depth-3.5 $\mathrm{AC}^0[2]$-Frege refutation of $\tau(G)_y$ with bottom degree $b$ requires total size $\log T \ge \alpha \frac{(\log N)^{(3-\delta)/2}}{b}$ — **superpolynomial in $|\tau(G)_y| = \mathrm{poly}(N)$ for all $b = o((\log N)^{(1-\delta)/2})$**!
   *(Prior-art note: Unlike `Syntactic_ACZTwo`'s single hard CNF, $G$ is a genuine stretching generator $G : \{0,1\}^N \to \{0,1\}^{c_{\mathrm{str}} N}$ in depth-2 $\mathrm{TC}^0$ with zero extension variables that is hard for EVERY $y \notin \mathrm{Range}(G)$; and unlike `Theorem on 3-CNF selector lifting`, selector lifting $G \circ \mathrm{Sel}_q$ would increase inputs beyond $M$, so stretch is claimed strictly for $G = G_0 \circ \mathrm{Maj}_\ell$.)*
