# Resolving Tomar's `Remark 4.9` (`Proposition on the edge-functional ceiling`) & Strassen Duality (`Proposition on spectral duality`)

> Research draft. Cross-check the claims and parameters against `audit-corrections.md`.

## Sources Added & Verification Script
- Downloaded Alman–Li–Pratt, *The edge of the asymptotic spectrum of tensors* (`arXiv:2604.01386v2`, Sept 27, 2026, 65 pp) into `alman-li-pratt-2026-edge-asymptotic-spectrum.pdf` (SHA-256 `b0e6a31868c630b36eb393404478758613093db92a4d98aed2b8c5037cd95851`, logged in `README.md` & `SHA256SUMS`).
- Extracted definitions, main theorems (`Thms 1.1–1.7`, `Prop 1.9`), and `Section 3.2.2` (*Higher-mode tensors*) into `ext_alp26_defs.txt` and `ext_alp26_highermode.txt`.
- Multi-scale verification script: `test_tensor_spectrum_bounds.py`.

---

## 1. `Proposition on the edge-functional ceiling` (Negative Resolution of Tomar's `Remark 4.9` Open Question)

**Proposition on the edge-functional ceiling (Unconditional, Arbitrary Field $K$):**
Let $K$ be any field, $M \in K^{N \times N}$ any matrix, and $CM = \sum_{x,y \in [N]} M_{xy}\,e_x^{(A)}\otimes e_x^{(A')}\otimes e_y^{(B)}\otimes e_y^{(B')}$ its 4-site tensor (`Tomar §4`). For **every** partition $\pi = \{P_1, \dots, P_m\}$ ($m \in \{2, 3\}$) of the 4 sites $\{A, A', B, B'\}$ and **every** Alman–Li–Pratt edge support functional $\Phi = \zeta^\theta \circ \mathrm{group}_\pi$ (`arXiv:2604.01386`, `Theorems 1.1–1.2`, $\theta \in \Theta^{(\kappa)}$ with $\sum_j \theta_j = 1, \theta_j \ge 0$, one $\theta_j = 0$) — and in fact for every grouped support/quantum functional with $\sum_j \theta_j = 1$ — writing $\Phi(E_{AA'}(q)) = q^a$ and $\Phi(E_{BB'}(q)) = q^b$, we have:
$$\Phi(CM) \;\le\; \prod_{j=1}^m r_j^{\theta_j} \;\le\; N^{\max(1,\, a+b)},$$
where $r_j = \mathrm{rank}_K(CM_{P_j \mid P_j^c})$. In particular, **no explicit Alman–Li–Pratt edge functional can achieve $\Phi(CH_1) > 2^{\max(1, a+b)}$** over any field.

*Proof:*
1. Restricting the grouped tensor $T = \mathrm{group}_\pi(CM)$ to the images of its local flattenings gives $T' \in K^{r_1}\otimes \dots \otimes K^{r_m}$ with $T \cong T'$ (up to zero padding). By both the entropy definition `Eq. (3)` ($H(P_j) \le \log_2 r_j$) and the Harder–Narasimhan formula `Theorem 1.2` ($\sum_u n_u^\rho m_u^{1-\rho} \le (\sum_u n_u)^\rho (\sum_u m_u)^{1-\rho} \le r_1^\rho r_2^{1-\rho}$ by Hölder's inequality), $\Phi(CM) \le \prod_j r_j^{\theta_j}$.
2. By `Eq. (2)` / `Theorem 1.5`, $a = 0$ if $A, A'$ share a part of $\pi$, and $a = \theta_{j(A)} + \theta_{j(A')}$ otherwise (similarly for $b$).
3. Exhaustive case check over all 6 size-3 partitions and 7 size-2 bipartitions:
   - *Size-3 partition $(P_1, P_2, P_3)$ with $|P_1| = 2$:* $r_2, r_3 \le N$. If $P_1 \in \{\{A,A'\}, \{B,B'\}\}$, $r_1 = \mathrm{rank}(M) \le N$, so $\Phi(CM) \le N^{\theta_1+\theta_2+\theta_3} = N \le N^{\max(1, a+b)}$. If $P_1$ holds one row site and one column site, $r_1 = |\mathrm{supp}(M)| \le N^2$, so $\Phi(CM) \le N^{2\theta_1 + \theta_2 + \theta_3} = N^{1+\theta_1}$, while both $AA'$ and $BB'$ cross from $P_1$ to $\{P_2, P_3\}$, giving $a + b = (\theta_1+\theta_2)+(\theta_1+\theta_3) = 1 + \theta_1$, hence $\Phi(CM) \le N^{a+b}$.
   - *Size-2 bipartition:* $r_1 = r_2 = r_{\mathrm{cut}}$. For $\{A,A'\}\mid\{B,B'\}$ ($r_{\mathrm{cut}} = \mathrm{rank}(M) \le N$, $a=b=0$), $\Phi \le N$; for $\{A,B\}\mid\{A',B'\}$ or $\{A,B'\}\mid\{A',B\}$ ($r_{\mathrm{cut}} = |\mathrm{supp}(M)| \le N^2$, $a=b=1$), $\Phi \le N^2$; for $1\mid 3$ cuts ($r_{\mathrm{cut}} \le N$, $a+b = 1$), $\Phi \le N$. $\square$

*(Note on `Alman–Li–Pratt §3.2.2`: The nonconstructive 4-mode existence result `Proposition 1.9` / `Corollary 3.16` characterizes $\widetilde{\mathrm{CR}}_{i,j}$, which itself satisfies $\mathrm{CR}_{i,j}(CM) \le \min(\dim V_i, \dim V_j) \le N$ and gives no explicit spectral point.)*

- **Multi-Scale Verification (`test_tensor_spectrum_bounds.py`):** Verified exact flattening ranks and `max_edge_ratio = 1.0000 <= 1.0` and `max_simplex_ratio = 1.0000 <= 1.0` across all 13 partitions and dense $\theta$-grids over both $\mathbb{Q}$ and $\mathbb{F}_2$ on $H_1, H_2$, $R_1, R_2$, Tomar's $\mathbb{F}_2$-descent matrices $B'_1$ (`4x4`), $B'_2$ (`8x8`), and sanity baselines $I_2, I_4, J_2, J_4$.

---

## 2. `Proposition on spectral duality` (Exact Strassen Positivstellensatz Equivalence)

Let $W_A := E_{AA'}(2)$, $W_B := E_{BB'}(2)$, and $\Delta(q) := \Delta_{\{A,A',B,B'\}}(q)$. For any $(a,b) \in [0,1]^2$, define the **$(a,b)$-cost** of a direct sum $\bigoplus_t E_{AA'}(u_t) \otimes E_{BB'}(v_t) \otimes \Delta(w_t)$ to be $\sum_t u_t^a v_t^b w_t$.

**Proposition on spectral duality:** Over any field $K$, the following are equivalent:
1. There exists a 4-site spectral point $\Phi \in \mathcal{X}_4(K)$ (with $\Phi(W_A) = 2^{a_\Phi}$, $\Phi(W_B) = 2^{b_\Phi}$) satisfying $\Phi(CH_1) > 2^{\max(1,\, a_\Phi + b_\Phi)}$.
2. There exists $\varepsilon > 0$ such that for all sufficiently large $k$, $(CH_1)^{\otimes k} = C_{H_k}$ admits no tensor restriction from a direct sum $\bigoplus_t E_{AA'}(u_t)\otimes E_{BB'}(v_t)\otimes \Delta(w_t)$ whose $(a,b)$-cost is $\le 2^{(\max(1, a+b) + \varepsilon)k}$ simultaneously for all $(a,b) \in [0,1]^2$ (equivalently, no restriction of balanced $(1/2, 1/2)$-cost $\le 2^{(1+\varepsilon)k}$ from direct sums with $u_t = v_t$ of the form $\bigoplus_j \Delta(w_j) \otimes (W_A \otimes W_B)^{\otimes j}$).

*Proof:*
- **$(1) \Rightarrow (2)$:** Let $\Phi \in \mathcal{X}_4(K)$ have $\Phi(W_A) = 2^a$, $\Phi(W_B) = 2^b$, and $\Phi(CH_1) = 2^{\max(1, a+b) + 2\varepsilon}$ ($\varepsilon > 0$). By monotonicity, additivity, and multiplicativity of $\Phi$, any restriction $(CH_1)^{\otimes k} \le \bigoplus_t E_{AA'}(u_t) \otimes E_{BB'}(v_t) \otimes \Delta(w_t)$ forces $\sum_t u_t^a v_t^b w_t \ge \Phi(CH_1)^k = 2^{(\max(1, a+b) + 2\varepsilon)k}$.
- **$(2) \Rightarrow (1)$ (Contrapositive via `OpenAI [64] Lemma 2.2`):** Suppose every $\Phi \in \mathcal{X}_4(K)$ satisfies $\Phi(CH_1) \le 2^{\max(1, a_\Phi + b_\Phi)}$. Fix any $\varepsilon > 0$ and choose an integer $m > 2/\varepsilon$. Define $Y_m := \Delta(2^m) \oplus (W_A \otimes W_B)^{\otimes m}$. For every $\Phi \in \mathcal{X}_4(K)$,
  $$\Phi(CH_1^{\otimes m}) \;\le\; 2^{m \max(1, a_\Phi + b_\Phi)} \;<\; 2^{\lceil \varepsilon m / 2 \rceil} \big(2^m + 2^{m(a_\Phi + b_\Phi)}\big) \;=\; \Phi\!\left(\Delta(2^{\lceil \varepsilon m / 2 \rceil}) \otimes Y_m\right).$$
  By `OpenAI [64] Lemma 2.2` (strict spectral comparison), there is an integer $K_0 \ge 1$ such that $(CH_1)^{\otimes mr} \le K_0 \cdot \Delta(2^{\lceil \varepsilon m / 2 \rceil r}) \otimes Y_m^{\otimes r}$ for all $r \ge 1$. Expanding $Y_m^{\otimes r} = \bigoplus_{j=0}^r \binom{r}{j} \Delta(2^{(r-j)m}) \otimes E_{AA'}(2^{jm}) \otimes E_{BB'}(2^{jm})$ yields a restriction whose $(a,b)$-cost for *every* $(a,b) \in [0,1]^2$ is at most $K_0 2^{\lceil \varepsilon m / 2 \rceil r} (2^m + 2^{m(a+b)})^r \le K_0 2^{(\max(1, a+b) + \varepsilon/2 + 1/m) mr} < 2^{(\max(1, a+b) + \varepsilon) k}$ for all sufficiently large $k = mr$. $\square$
