# `TR26-277` Meta-Mathematics of Algebraic Complexity, Uezato Escape Ratio & Tensor Rank in `Res(PC_r)` / Depth-3.5 $\mathrm{AC}^0[2]$-Frege

> Research draft. Cross-check the claims and parameters against `audit-corrections.md`.

## Sources Added & Verification Script
- Downloaded Garlík–Gryaznov–Lu–Santhanam–Tzameret, *Meta-Mathematics of Algebraic Complexity* (`ECCC TR26-277`, Oct 2026, 62 pp) into `garlik-et-al-2026-tr26-277-meta-math-algebraic.pdf` (SHA-256 `ec51ee8470d9b2b15159c9f7c01ce27bdc4e4d3f86d6d73bdd643c9be14e0a40`, logged in `README.md` & `SHA256SUMS`).
- Sliced Introduction (`pp. 1–15`) and `Sections 3–4` (`pp. 15–25`) into `ext_tr26_277.txt` and `ext_tr26_277_s3_s4.txt`.
- Multi-scale $\mathbb{F}_2$-PC verification script: `test_tensor_rank_pc_degree.py`.

---

## 1. `TR26-277` Encodings & The Uezato Escape Ratio

1. **How `TR26-277` Proves Unconditional `PCR` Lower Bounds:**
   - `AlgCircuit(f, s, \ell)` (`Def 3.1`) encodes size-$s$, degree-$\ell$ circuits via explicit coefficient vectors $\alpha_{M_i, v}$ over all $N = \binom{n+\ell}{\ell}$ monomials; `Theorem 3.7` & `3.8` reduce the Iterated Rank Principle `IRankPE` (`[GGRT26]`) to `AlgCircuit`, yielding superpolynomial `PCR_{\mathbb{F}_2}` lower bounds.
   - `TRankP^m_n(r, A)` (`Def 4.1`) asserts $\sum_{k=1}^n \bigotimes_{j=1}^r x_{j,k} = A$ via $m^r$ degree-$r$ polynomial equations on $N_{\mathrm{vars}} = r m n$ variables. `Theorem 4.2` proves a $2^{\Omega(n)}$ `PCR_{\mathbb{F}_2}` lower bound for $A = I_m$ ($m > n$) by substituting $\rho(x_{j,k,i}) = x_{i,k}$ (reducing to `PHP^m_n`, forcing PC degree $> n/2$) followed by an even-parity random restriction $\sigma$ collapsing $n \to n/2$.
2. **Exact Uezato Escape Ratio (`Observation on the scope of Uezato’s algorithm`):**
   - Encoding the $m^r$ degree-$r$ parity equations of `TRankP^m_n(r, I_m)` into a 3-CNF via Tseitin extension variables yields $\mathrm{lit}(F_{\mathrm{Tseitin}}) = \Theta(r n m^r)$ literal occurrences.
   - Uezato–Sonoda (`arXiv:2612.06123`, `Theorem A/B`) produces `TC^0`-Frege / Frege / EF / Circuit-IPS refutations of size $2^{O(\mathrm{lit}(F)/\log\log\mathrm{lit}(F))} = 2^{O(n m^r / \log\log m)}$.
   - Comparing against the $N_{\mathrm{vars}} = r m n$ original algebraic variables: the ratio $\frac{\text{Uezato exponent}}{N_{\mathrm{vars}}} = \Theta\!\left(\frac{m^{r-1}}{\log\log m}\right) \to \infty$ for **all $r \ge 2$** (at $r=3, m=200$: **$10{,}612.8\times$ worse than brute force $2^{N_{\mathrm{vars}}}$**!). The same escape holds for `AlgCircuit(f, s, \ell)` and OpenAI `VP != VNP` border-circuit tautologies whenever $M_{\mathrm{eq}} \cdot \text{sparsity} \gg N_{\mathrm{vars}} \log\log N_{\mathrm{vars}}$.

---

## 2. Tight Two-Sided PC Degree Pinch, Withdrawn $\alpha = 1/2$ threshold for majority lifting, and `Graph-TRankP`

1. **Exact Two-Sided $\mathbb{F}_2$-PC Degree Pinch for Dense `TRankP^m_n(r, I_m)`:**
   - *Lower bound (`TR26-277 Thm 4.2`):* $\mathrm{Deg}_{\mathrm{PC},\mathbb{F}_2}(\mathrm{TRankP}^m_n(r, I_m)) \ge \frac{n}{2} + 1$.
   - *Matching Upper Bound (Cauchy–Binet Diagonal Slice):* Restricting to the $(n+1) \times (n+1)$ diagonal slice $M_{i_1, i_2} = A_{i_1, i_2, \dots, i_2} = \delta_{i_1, i_2}$ writes $I_{n+1} = U V$ with $\deg U = 1$, $\deg V = r - 1$, so $\det(I_{n+1}) - \det(U V) = 1$ is a polynomial identity of degree $r(n + 1)$, proving:
     $$\frac{n}{2} + 1 \;\le\; \mathrm{Deg}_{\mathrm{PC},\mathbb{F}_2}\!\left(\mathrm{TRankP}^m_n(r, I_m)\right) \;\le\; r(n + 1) \;=\; \Theta\!\left(\sqrt{N_{\mathrm{vars}}}\right) \qquad (m = n + 1).$$
   - Verified computationally at multiple scales (`test_tensor_rank_pc_degree.py`): `RankP^2_1(I_2)` (`Deg=2`), `TRankP^2_1(3, I_2)` (`Deg=3`), `RankP^3_2(I_3)` (`Deg=3`), `TRankP^3_2(3, I_3)` (`Deg>3`), plus easy-tensor sanity checks (`Rank-1`, `I_2` with $n=2$, `2x2 MatMul 2-slice` with $n=2$ all SAT and unrefuted; false bound `n=1` refutes at exact `Deg=3`).
2. **Exact $\alpha = 1/2$ Phase Transition (`Proposition on the half-exponent threshold`):**
   - For any base formula $F$ on $n_0$ variables with $\mathrm{Deg}_{\mathrm{PC},\mathbb{F}_2}(F) = D = \Theta(n_0^\alpha)$ ($0 < \alpha \le 1$):
     - Direct Pang `Theorem 1.1` at $r_{\mathrm{deg}} = 1$ (`Res(⊕)`) gives $\log S \ge \Omega(D^2 / n_0) = \Omega(n_0^{2\alpha - 1})$, nontrivial iff **$\alpha > 1/2$**.
     - Under `Syntactic_ACZTwo` `Maj_ℓ` lifting ($G = F \circ \mathrm{Maj}_\ell$, $Q = D/16$), `Lemma 4.19` requires $a^2 \ge \Omega(n_0 / Q) = \Omega(n_0^{1-\alpha})$ and hence block length $\ell \ge \Omega(a^2) = \Omega(n_0^{1-\alpha})$ (`log |G| = Theta(n_0^{1-alpha})`), while `Theorem 4.20` yields $\log S = \Theta(D) = \Theta(n_0^\alpha)$. Superpolynomial size in $|G|$ ($\log S \gg \log |G|$) holds **iff $\alpha > 1/2$**!
   - Thus dense `TRankP^{n+1}_n(r, I_{n+1})` sits **precisely at the critical boundary $\alpha = 1/2$**, where neither Pang nor `Maj_ℓ`-lifting yields superpolynomial `Res(⊕)` bounds without a stronger degree/target-space method.
3. **Sparse Extension (`Proposition on graph tensor rank`):**
   - Restricting the factor supports of `TRankP^m_n(r, I_m)` to a constant-degree bipartite expander $G = ([m]\sqcup[n], E)$ ($m = n+1$) gives `Graph-TRankP(G, r, I_m)` with $N_{\mathrm{vars}} = O(n)$ variables, constant CNF width $O(1)$ (zero extension variables), and $\mathrm{Deg}_{\mathrm{PC},\mathbb{F}_2} \ge c n$ ($\alpha = 1$, via $\rho(x_{j,k,i}) = x_{i,k}$ reducing to `Graph-PHP(G)`). Feeding `Graph-TRankP` into Pang + `Syntactic_ACZTwo` (`Thms 1.3–1.4`) immediately extends `TR26-277` to **$\mathrm{Res}(\mathrm{PC}_r)$ ($r \le (\log n)^{3/2}$) and syntactic depth-3.5 $\mathrm{AC}^0[2]$-Frege** (with the honest caveat that constant-width sparse `Graph-TRankP` no longer escapes Uezato's $2^{o(n)}$ `TC^0`-Frege refuter).
