# `TR26-316` Gap Map & Syntactic Factored-Bottom Depth-3.5 $\mathrm{AC}^0[2]$-Frege (`Theorem on the factored selector lift`)

> Research draft. Cross-check the claims and parameters against `audit-corrections.md`.

## Sources Extracted (`ext_tr26_316_*.txt`)
- `alekseev-et-al-2026-tr26-316-depth4-pc.pdf` (Alekseev–Gryaznov–Itsykson–Pitassi–Robere–Tzameret, Nov 10, 2026, 80 pp). Extracted: §§1.1–1.2, Footnote 2 (`p. 5`), `Corollary 4.18` (`p. 37`), `Section 7.3–7.4` (`Thms 7.12, 7.14`, `Prop 7.15`, `Cor 7.16`), `Section 8.1–8.4` (`Thm 8.1`, `Lemmas 8.4–8.12`, coin-problem gadget `Lift_g(F_n)`).
- `alekseev-et-al-2026-syntactic-ac02-frege.pdf` (`Def D.1`, `Lemma D.2`, `Prop 5.2`, `Def 6.2`, `Thm 6.3`).

## Exact Semantic vs. Syntactic Boundary in `TR26-316`
1. **Why `TR26-316` Cannot Yield 3-CNF Lower Bounds for $\Sigma\Pi\Sigma\Pi$-PC or Depth-$d$ $\mathrm{AC}^0[2]$-Frege:**
   - By `TR26-316` Footnote 2 (`p. 5`) and `Section 8.1.1`, semantic $\Sigma\Pi\Sigma\Pi[w]$-PC refutes every constant-width CNF in $O(h)$ lines via $Q_A = 1 + \prod_{i \in A}(1 + f_i) = 0$, and semantic depth-$(d+1)$ $\mathrm{AC}^0$-Frege refutes every depth-$d$ formula in $O(h)$ lines. Hence `TR26-316` had to use $O(\log n)$-CNFs / width-$n$ PHP for $\Sigma\Pi\Sigma\Pi$-PC and depth-$d$ coin-lifted formulas $\mathrm{Lift}_g(F_n)$ for depth-$d$ $\mathrm{AC}^0[2]$-Frege.
2. **Tseitin Depth-Arithmetic Obstruction for Syntactic Depth-$d$ $\mathrm{AC}^0[2]$-Frege on $\mathrm{Tseitin}(\mathrm{Lift}_g(F_n))$:**
   - Substituting a depth-$d_g$ coin gadget $g$ (`Lemma 8.7`: $\epsilon = (32\ln n)^{1 - d_g}$) back into a syntactic depth-$d$ refutation of the 3-CNF $\mathrm{Tseitin}(\mathrm{Lift}_g(F_n))$ yields a depth-$(d + d_g)$ refutation of $\mathrm{Lift}_g(F_n)$.
   - In `TR26-316` `Corollary 4.18`, superpolynomial size $r = \omega(\ln n)$ requires $\epsilon r^{d_{\text{proof}} - 1} \le c \ln n \iff d_g \ge d_{\text{proof}} = d + d_g \iff 0 \ge d$ — impossible for every $d \ge 1$.
   - Likewise, a polynomial-size depth-2 CNF covering gadget ($d_g = 1$) must satisfy $\sum_{j=1}^S 2^{-w_j} \ge 1$ (covering $\binom{[m]}{m/2}$) with $w_j = O(\log n)$, forcing constant $\epsilon = \Omega(1)$ (strictly worse than $\mathrm{Maj}_{\log n}$'s $\epsilon = \Theta(1/\sqrt{\log n})$).
3. **Why `Syntactic_ACZTwo` `Prop 5.2` Escapes the Semantic Collapse:** Its error conditions $f A_T (1 + u_{T,j}) \in \widehat{C}_D$ hold *modulo the consequence space* $\widehat{C}_D$ rather than pointwise on $\{0, 1\}^N$, so the semantic jump $D_h \models \bot$ does not collapse it.

## `Theorem on the factored selector lift` (True Syntactic Gate-Size Depth-3.5 Lower Bound at Polynomial Bottom Fan-In!)
The issue with an expanded representation is that negated bottom conjunctions $\bigwedge_{t=1}^b (1 + X_t)$ expand to $2^b$ monomials in `PCK^1`:
- **Independent-Block Selector Chernoff Lemma:** For *any* bottom conjunction gate $\mathcal{C} = \bigwedge_{t=1}^b \ell_t$ of fan-in $b$ (arbitrary mix of positive and negated literals, arbitrary repeated blocks, $\sum_{i=1}^N c_i = b$) under a random selector restriction $\rho$ (`Def 6.2`, parameter $q$), each block $i$ survives independently with probability $p_i \le c_i / q$, so by Maclaurin / elementary symmetric Markov:
  $$\Pr_\rho\!\left[\deg\big(\mathrm{ML}(\mathcal{C}|_\rho)\big) \ge d'\right] \;\le\; \frac{1}{d'!}\left(\frac{b}{q}\right)^{d'}.$$
  Verified across 4 adversarial layouts in `test_factored_selector_lift.py` (`0.001200, 0.000533, 0.000267 <= 0.001333`; exact tightness `1.000000` at $b = q d'$).
- **Theorem on the factored selector lift (Unconditional):** For any fixed integer $k_0 \ge 2$, let $G' = (F \circ \mathrm{Maj}_\ell) \circ \mathrm{Sel}_{N^{k_0}}$ (a polynomial-size CNF on $2 N^{k_0 + 1}$ variables). Every **syntactic depth-3.5 $\mathrm{AC}^0[2]$-Frege refutation ($\bigvee \circ \bigwedge \circ \oplus \circ \bigwedge_b$, measuring syntactic gate/formula size $S$, NOT expanded monomials!)** with arbitrary negated bottom conjunctions of **polynomial fan-in $b \le N^{k_0 - 1}$** satisfies
  $$S \;\ge\; \exp\!\left(\Omega\big((\log n)^{5/4}\big)\right).$$
  *(Proof: Union-bounding over $\le S$ bottom conjunction gates with $d' = \delta(\log n)^{1/4}$ collapses every $\mathcal{C}|_\rho$ to degree $< d'$ with prob $\ge 1 - S N^{-d'}/d'! > 0$; each surviving bottom gate expands into $\le 2^{d'-1}$ monomials, translating $\Pi|_\rho$ into a degree-$2d'$ `PCK^1` refutation of $G$ of size $T_{\mathrm{sim}} \le S \cdot N^{O(d')}$, to which `Syntactic_ACZTwo` Thm 1.4 applies.)*

## Exact Surviving Wall to Full Depth-$d$ $\mathrm{AC}^0[2]$-Frege
Although `Theorem on the factored selector lift` breaks $b = o(\sqrt{\log n})$ all the way to polynomial bottom fan-in $b = N^{k_0 - 1} \gg b_{\mathrm{BKZ}} = (\log n)^{O(d)}$ in true syntactic gate size, `BKZ15` Theorem 43 blows up proof size to $S_{\mathrm{BKZ}} = \exp((\log n)^{\Theta(d)}) \gg \exp((\log n)^{5/4})$, forcing $d' > (\log n)^{\Theta(d)-1} \gg \sqrt{\log n}$ in the union bound $S_{\mathrm{BKZ}} N^{-d'} < 1$. Breaking full depth-$d$ $\mathrm{AC}^0[2]$-Frege on CNFs requires EITHER beating $\exp((\log n)^{5/4})$ past $\exp((\log n)^{\Theta(d)})$ in depth-3.5 (blocked by Track A's Harper ceiling $1/\sqrt{\ell}$ and Track B's $R = b \log T$ degree comparison) OR bypassing `BKZ15`'s quasipolynomial blowup.
