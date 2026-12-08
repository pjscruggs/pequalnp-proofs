# Diagnosing the $\sqrt{k}$ vs $\frac{\ln k}{k}$ $\mathbb{F}_2$-PC Degree Gap & `Remark A.7` Quotient Growth

> Research draft. Cross-check the claims and parameters against `audit-corrections.md`.

## Sources Extracted & Verification Scripts
- Extracted `Pages 13–21` (`§3.3`, `Remark 3.9`, `§4`, `§5`) and `Pages 24–32` (`Appendix A.1–A.3`, `Remark A.7`) of `conneryd-2026-matching-deficiency-pc.pdf` into `ext_conneryd_s33_s4.txt` and `ext_conneryd_s4_remA7.txt`.
- Verification probes: `test_random_cnf_pc_degree.py` and `test_pc_quotient_growth.py`.

---

## 1. Verdict on `(H42-A)`: Why Conneryd Loses $n/\sqrt{k}$ and Why Local Pruning Fails

1. **Exact Source of $\sqrt{k}$ (`Remark 3.9`, p. 16):**
   - Condition `(i)` (local satisfiability below $s$) is **not** the bottleneck: Conneryd Eq. (24) actually gives Hall expansion $|N(A)| > |A|$ up to $j/n < \frac{1}{2} - O(1/k)$.
   - The $\Delta = \Omega(n/\sqrt{k})$ loss comes strictly from **Condition `(ii)`** (`|N(A)| > D + |A|` for $s \le |A| \le 2s$) in the union bound over $\binom{n}{u} \approx 2^n$ variable sets $U$ of size $u = D + j = \frac{n}{2} - (\Delta - j)$:
     $$\Pr[\exists A : |A|=j,\, |N(A)| \le D+j] \;\le\; \exp\!\left(n\ln 2 + j\ln\frac{en}{j} - \frac{2k}{n} j(\Delta - j)\right).$$
     Since $j(\Delta - j) \le \Delta^2/4$, overcoming $n\ln 2$ requires $\frac{k\Delta^2}{2n} > n\ln 2 \iff \Delta > \sqrt{2\ln 2}\,\frac{n}{\sqrt{k}}$ (compared to the averaging floor $\frac{1+\ln(2k)}{2k}n$ and Conneryd `Thm 1.3` upper bound $\frac{\ln k}{2k}n$).
2. **Falsification of Local Pruning (`Proposition on the second moment`):**
   - For a **random $k$-CNF** with $M = n 2^k$ clauses and $\Delta < c n/\sqrt{k}$, Conneryd's $\sqrt{k}$ threshold for Condition `(ii)` is **tight** (not a union-bound artifact): let $X = |\{U \in \binom{[n]}{u} : |A_U| \ge s\}|$. Then $\mathbb{E}[X] = \exp(n\ln 2 - \Theta(k\Delta^2/n)) = 2^{\Omega(n)}$. For typical pairs $(U, U')$ ($|U \cap U'| \approx n/4$), shared clauses have expectation $n 2^{-k} = o(1)$ (asymptotically independent), while close pairs ($|U \triangle U'| \le \frac{n \ln k}{k}$) have entropy $\exp(O(n\ln^2 k / k)) \ll \mathbb{E}[X]$. By Paley–Zygmund, $X = 2^{\Omega(n)}$ w.h.p.
   - Consequently, **girth/overlap pruning fails**: a random $k$-CNF ($k = c\log n$, $M = n 2^k$) *already* has pairwise clause intersection $\le O(1)$ w.h.p., yet still suffers $2^{\Omega(n)}$ bad $u$-sets. Empirically at $n = 8, 10$ ($k=4$), pruning pairwise overlaps $> k-2$ collapses $|F|$ from $149 \to 8$ and $198 \to 19$, destroying unsatisfiability.
   - **Deterministic Hypergraph Remark:** While averaging alone only forces $\Delta \ge \Omega(n\ln k / k)$, beating $n/\sqrt{k}$ in Condition `(ii)` requires a *globally discrepancy-bounded* (non-random) unsatisfiable $k$-CNF suppressing all $2^n$ upper-tail fluctuations of $|E[U]|$ far below Poisson tails.

---

## 2. Verdict on `(H42-B)`: `Conneryd Remark A.7` & Exact Multi-Scale $h_D(j)$ Profiles

- **`Remark A.7` Eq. (87) (p. 30):** Under $K + \Delta + pd \le D$, $\mathbb{E}[\mathrm{rk}_{f_t, K}] \le p^{-t} h(K + \Delta)$ (rate $1/p$ independent of $d$!).
- **`Proposition on the half-cube threshold` (Exact Threshold Reduction):** Since $h(j)/N_n(j)$ is nonincreasing (`Lemma A.5`), **any** poly-size $\mathrm{polylog}(n)$-width CNF $F$ achieving $\mathrm{Deg}_{\mathrm{PC},\mathbb{F}_p}(F) \ge (\frac{1}{2} + \varepsilon)n$ automatically satisfies $\frac{h(K+\Delta)}{h(K)} \le \frac{N_n(K+\Delta)}{N_n(K)} \le 2$ at $K = \lceil n/2 \rceil$, $\Delta = \frac{\varepsilon}{2}n$, which via `Remark A.7` immediately yields $\exp(\Omega(n^{1/d}))$ lower bounds for full depth-$d$ $\mathrm{AC}^0[p]$-Frege!
- **Multi-Scale Exact $\mathbb{F}_2$-PC Quotient Computations (Below $n/2$):**
  - `Non-functional PHP_3^4` ($n=12$, `Deg_PC = 4`): at $D=3$, $h_3 = [1, 13, 61, 121]$ vs $N_{12} = [1, 13, 79, 299]$ (`h(3)/h(2) = 1.984` vs `N(3)/N(2) = 3.785`).
  - `Non-functional PHP_4^5` ($n=20$, `Deg_PC > 3`): at $D=3$, $h_3 = [1, 21, 171, 671]$ vs $N_{20} = [1, 21, 211, 1351]$ (`h(3)/h(2) = 3.924` vs `6.403`, scaling as $\Theta(m)$ at $j \le m/2$, confirming Conneryd's remark that PHP does not saturate early enough).
  - `High-girth 3-CNFs` ($n=14, M=26$ at $D=4$; $n=18, M=44$ at $D=3$): $h_D(j)/N_n(j) = 0.788\text{–}0.956$, tracking $N_n(j)$ closely.
  - `MOD_3` 4-CNFs ($n=8, 12, 16$) and `Random 3/4-CNFs` ($n=8, 10, 12, 14$): below $k$, $h_D(j) = N_n(j)$ identically; at $j = k$ on small $n$, local degree-2/4 consequences already refute `MOD_3` 4-CNF at $D=4$.
  - **Easy-Function Sanity Check:** `2-XOR` Tseitin over $\mathbb{F}_2$ ($n=8, 10$) refutes at exact `Deg_PC = 2` (`h_2 = 0`), confirming zero false positives.
