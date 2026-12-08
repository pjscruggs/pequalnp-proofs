# Direct 3-Level Pang Simulation for Depth-4 $\mathrm{AC}^0[2]$-Frege (`Theorem on the three-level simulation ceiling`)

> Research draft. Cross-check the claims and parameters against `audit-corrections.md`.

## Sources Extracted & Verification Script
- Extracted `Pages 22–23` (`Theorems A.1–A.3`, `Def A.4`) and `Pages 33–35` (`Section A.4–A.5`) of `conneryd-2026-matching-deficiency-pc.pdf` into `ext_conneryd_thmA3_sA4.txt`.
- Multi-scale verification script: `test_depth_four_simulation.py`.

---

## 1. Exact Impossibility Theorem: `Theorem on the three-level simulation ceiling`

**Theorem on the three-level simulation ceiling (Exact Quantitative Ceiling for 3-Level One-Sided RS Simulations):**
Let $\widehat{C}_D \subseteq \mathcal{R}_N$ be any admissible target space on $N$ variables with degree budget $D \le N$, and let a 3-level one-sided Razborov–Smolensky common-multiplier simulation (`Conneryd Theorem A.3` at $\ell_{\text{depth}} = 3$ or `Syntactic_ACZTwo §5` extended to 3 Boolean layers) draw its multiplier $f$ from $V_K$ ($K < N/2$) with per-factor contraction governed by Pang's degree-comparison ratio $\eta_K(d) \le \frac{1}{2} M_N(K - d)/M_N(K)$. Set $\delta := \frac{N - 2K}{2N} \in (0, 1/2)$.
1. **Non-Asymptotic Binomial Step-Down Bound:** For every $0 \le d \le K < N/2$,
   $$\frac{M_N(K - d)}{M_N(K)} \;\le\; \left(\frac{K}{N - K}\right)^d \;=\; \left(\frac{1 - 2\delta}{1 + 2\delta}\right)^d \;<\; e^{-4 \delta d}, \qquad \eta_K(d) < \frac{1}{2} e^{-4\delta d}.$$
   *(2-line proof: $\binom{N}{j-d} \le (\frac{K}{N-K})^d \binom{N}{j}$ termwise for $d \le j \le K$, summed over $j$; and $\ln\frac{1-x}{1+x} < -2x$ at $x = 2\delta$. Verified at $N=20, 50, 100$ for all $K \in [N/4, N/2-1]$, $d=1..9$.)*
2. **Exact 3-Level Size Ceiling:** Achieving error $\varepsilon_i = (1 - \eta_K(\Delta_{i-1}))^{t_i} \le S^{-1}$ across 3 randomized layers ($\Delta_1 = t_1, \Delta_2 = t_1 t_2, \Delta_3 = t_1 t_2 t_3 \le D$) forces $t_i \ge (\log_2 S) e^{4\delta \Delta_{i-1}}$, hence $\Delta_2 \ge (\log_2 S)^2$ and $D \ge \Delta_3 \ge (\log_2 S)^3 e^{4\delta (\log_2 S)^2}$, yielding unconditionally:
   $$\log_2 S_{\max} \;\le\; \frac{1}{2}\sqrt{\frac{\ln D}{\delta}} \;=\; \sqrt{\frac{N \ln D}{2(N - 2K)}}.$$
3. **Consequences Across All Regimes (Verified Numerically at $\log_2 N \in \{100, 1000, 10000\}$):**
   - `Syntactic_ACZTwo` `Maj_ℓ` or Conneryd random $k$-CNF ($\delta = \Theta(1/\sqrt{\log n})$): $\log_2 S_{\max} = O((\log n)^{3/4}) \ll \log n$ (`38.1` at $\log_2 N = 10^4$).
   - Even a hypothetical optimal random $k$-CNF matching `Conneryd Thm 1.3` ($\delta = \frac{\ln\log n}{2c\log n}$): $\log_2 S_{\max} \le O(\log n / \sqrt{\ln\log n}) \ll \log n$ (`300.9` at $\log_2 N = 10^4$).
   - **Necessary Condition for Superpolynomial Depth-4:** Any 3-level RS common-multiplier simulation proving superpolynomial depth-4 lower bounds on a poly-size formula MUST achieve **$\delta = o(1/\log N)$** (i.e., $K = \frac{N}{2} - o(\frac{N}{\log N})$).

---

## 2. Why `Maj_ℓ`-Lifting Cannot Compound with High-PC-Degree Base Formulas & Fan-In Splitting

1. **`Maj_ℓ`-Lifting Saturates (No Compounding with Conneryd's Random $k$-CNF):**
   Attempting to compose $G = F_{\text{Conneryd}} \circ \mathrm{Maj}_\ell$ with $Q = (\frac{1}{2} - 2\varepsilon)n$ and $a = O(\varepsilon) = O(1/\sqrt{k})$ (which would give $\delta = a/\sqrt{\ell} = O(1/\log n)$!) fails `Lemma 4.19` Eq. (34): the exclusion rate is $\varepsilon_{\text{excl}} \approx \exp(-\Theta(\varepsilon^2 n)) = \exp(-\Theta(n/\log n))$, whereas at $Q = (\frac{1}{2}-2\varepsilon)n$, a random $Q$-set contains $\mathbb{E}[|A_Q|] = n e^{-4\varepsilon k} = n e^{-O(\sqrt{\log n})}$ clauses of $F$, crushing $h_F(Q)/N_n(Q) \le \exp(-n e^{-O(\sqrt{\log n})}) \ll \varepsilon_{\text{excl}}$. Thus the leak $\varepsilon_{\text{excl}} M_N(K) / h \gg 1$ destroys the rank argument.
2. **Fan-In Threshold Splitting (`Def A.4`):**
   - On high-fan-in parity disjunctions ($m = 16 \gg t_1$ at $N = 8, 10$), empirical rank contraction per RS factor stays $\ge 0.50$ (`0.661, 0.654, 0.542, 0.573` at $N=10$), so $t_1 \ge \log_2 S$ is unavoidable whenever unbounded bottom fan-in is permitted.
   - **Clean Corollary (`Proposition on bounded-middle-fan-in depth four`):** If the *middle* layer has bounded fan-in $b_2$ ($\bigvee \circ \bigwedge_{b_2} \circ \bigvee \circ \oplus_1$, with unbounded bottom $\bigvee$ of parities and unbounded top $\bigvee$), `Def A.4` evaluates Level 2 *exactly* (zero error, $\Delta_2 = b_2 \Delta_1$), reducing the simulation to 2 randomized layers over `Syntactic_ACZTwo`'s $\widehat{C}_D$ and giving $\log S \ge \alpha (\log n)^{3/2} / b_2$ (superpolynomial for all $b_2 = o(\sqrt{\log n})$). *(Not a breakthrough past $o(\sqrt{\log n})$ — classified as a direct corollary of `Conneryd Thm A.3` + `Syntactic_ACZTwo §4–5`.)*
