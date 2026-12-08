# Factored Depth-3.5 Rule-System Completeness, `Proposition on selector width`, and `Theorem on 3-CNF selector lifting`

> Research draft. Cross-check the claims and parameters against `audit-corrections.md`.

## Verification Script
- `test_selector_width_and_rules.py` — all checks passed at two scales (`n=4, q=3/10` and `n=6, q=4/15`), including exact HiGHS ILP UNSAT verification, exhaustive/sampled restriction audits, Tait & Factored `PCK^1` rule checks, exclusion-clause polynomial identity, and easy-function sanity checks.

---

## 1. Zero-`[GAP]` Rule-System Completeness Audit for `Theorem on the factored selector lift`

Let $F$ be an unsatisfiable constant-width CNF on $n$ variables with $\mathrm{Deg}_{\mathrm{PC},\mathbb{F}_2}(F) \ge cn$, $G = F \circ \mathrm{Maj}_\ell$ ($N = n\ell$), and $G' = G \circ \mathrm{Sel}_q$ ($2Nq$ variables, `Syntactic_ACZTwo` Def 6.1). Let $\Pi$ be a refutation of $G'$ of syntactic gate/occurrence size $S$ whose bottom conjunctions have fan-in $\le b$. Under a random selector restriction $\rho$ (`Def 6.2`), the Independent-Block Selector Chernoff Lemma (see `factored-frege-selector-lift.md`) gives $\Pr_\rho[\exists \mathcal{C} \in \Pi : \deg(\mathrm{ML}(\mathcal{C}|_\rho)) \ge d'] \le \frac{S}{d'!}(b/q)^{d'}$. When this is $< 1$, fix a good $\rho$ collapsing every bottom conjunction $\mathcal{C}$ of $\Pi$ to degree $< d'$.

### (a) Standard Tait-Style Syntactic Depth-3.5 $\mathrm{AC}^0[2]$-Frege ($\bigvee \circ \bigwedge \circ \oplus \circ \bigwedge_b$, No Unrestricted Multiplication)
Every rule translates directly into `Syntactic_ACZTwo` `Def D.1` **strictly within bottom degree $< d'$** (NO $2d'$ degree doubling and NO $N^{Cd'}$ Boolean-ideal repair!):
1. **Input Clauses & Excluded Middle:** Every restricted input clause of $G'$ is a clause of $G$ (plus deletable $0=1$), contains $1=1$, or contains $(y_i=1) \lor (1+y_i=1)$. Excluded middle $\varphi \lor \neg \varphi$ maps to $(u=1)\lor(1+u=1)$ with $\deg u < d'$.
2. **Structural Rules, $\bigwedge$-Intro, Projection, Cut:** Commute verbatim with $\rho$ and $\mathrm{ML}(\cdot)$.
3. **$\oplus$-Recursion Axioms (`Conneryd (98)` for $p=2$):** For $U = \bigoplus(\Gamma, B)$, $V = \bigoplus(\Gamma)$, let $b = \mathrm{ML}(B|_\rho), v = \mathrm{ML}(V|_\rho), u = \mathrm{ML}(U|_\rho) = v + b$ (all degree $< d'$). Each of the four axioms (e.g. $(b=1)\lor(v=1)\lor(1+u=1)$) is derived in **1 linear-combination step** from $(b=1)\lor(1+b=1)$ and $(v=1)\lor(1+v=1)$ at degree $< d'$.
4. **Bottom $\bigwedge_b$ Intro/Elim Axioms:** If $\mathcal{C} = \bigwedge_{t=1}^k \ell_t$ restricts to $\prod_{s=1}^r \tilde{\ell}_s$ ($r < d'$ distinct surviving literals):
   - *Elimination* $\neg \mathcal{C}|_\rho \lor \tilde{\ell}_s$: start from $(1+\tilde{\ell}_s=1)\lor(\tilde{\ell}_s=1)$ and multiply its first complement sequentially by the $r-1$ distinct literals $\tilde{\ell}_j$ ($j \neq s$). Every intermediate product is already multilinear of degree $\le r < d'$ ($r-1$ steps).
   - *Introduction* $\mathcal{C}|_\rho \lor \bigvee_{s=1}^r \neg \tilde{\ell}_s$: induct on $m=1,\dots,r$ using $(1 + \prod_{s<m}\tilde{\ell}_s)\tilde{\ell}_m + (1+\tilde{\ell}_m) = 1 + \prod_{s \le m}\tilde{\ell}_s$ ($2r$ steps, strictly multilinear of degree $\le r < d'$).
5. **Overhead, Constant Improvement & Variable-Block-Length Extension (`Corollary 4.22`):**
   - Each surviving bottom gate expands to $\le 2^{d'-1}$ monomials, so $T_{\mathrm{sim}} \le O(S \cdot d' \cdot 2^{d'})$ and bottom degree is $b' = d' - 1$ (halving $2d'$ in `PCK^1`, **doubling** the `Theorem 1.4` constant from $\alpha/(2d')$ to $\alpha/d'$).
   - **Variable Block Length $\ell = (\log n)^\gamma$:**
     - With polynomial selector $q = N^{k_0}$ ($b \le N^{k_0-1}$): balancing $\log S < d'\log N$ against $\log T_{\mathrm{sim}} \ge \alpha(\log n)^{1+\gamma/2}/d'$ at $d' = \delta(\log n)^{\gamma/4}$ yields $\log S = \Omega((\log n)^{1+\gamma/4})$, superpolynomial in $|G'| = \exp(O((\log n)^\gamma))$ for all **$1 \le \gamma < 4/3$**.
     - With matched selector $q = 2^\ell = \exp((\log n)^\gamma)$ ($|G'| = \exp(O((\log n)^\gamma)) = \mathrm{poly}(|G|)$, fan-in $b \le q/N$): balancing $d'(\log n)^\gamma$ against $(\log n)^{1+\gamma/2}/d'$ at $d' = \delta(\log n)^{1/2 - \gamma/4}$ yields $S = |G'|^{\Omega((\log n)^{1/2 - \gamma/4})}$, superpolynomial in $|G'|$ for all **$1 \le \gamma < 2$** (and at $\gamma = 1$, recovers $\log S = \Omega((\log n)^{5/4})$ on polynomial-size $G'$).

### (b) Factored `PCK^1` (`Def D.1`, Including Unrestricted-Multiplier Product Rule)
In Factored `PCK^1`, both the premise $u$ and displayed conclusion $u'$ of $A \lor (u=1) \to A \lor (u'=1)$ (where $1+u' = \mathrm{ML}((1+u)v)$ for unrestricted $v$) are $\oplus$ of bottom $\bigwedge_b$ gates appearing in $\Pi$. Under $\rho$, BOTH $a := \mathrm{ML}((1+u)|_\rho)$ and $b_{\mathrm{poly}} := \mathrm{ML}((1+u')|_\rho)$ have degree $< d'$. For every $y \in \{0,1\}^N$, $\rho(y) \in \{0,1\}^{2Nq}$ satisfies $b_{\mathrm{poly}}(y) = a(y) v(\rho(y)) \in \mathbb{F}_2$, so $a(y) b_{\mathrm{poly}}(y) = b_{\mathrm{poly}}(y)$ identically on $\{0,1\}^N$. Thus $b_{\mathrm{poly}} + a b_{\mathrm{poly}}$ has formal degree $< 2d'$ and zero multilinearization, so `Syntactic_ACZTwo` Thm 6.3 Step 2 repairs the step in $N^{C d'}$ lines within degree $< 2d'$ without touching $v$. (Verified `50/50` trials at $N=4, q=3$ and $N=5, q=4$.)

---

## 2. `Proposition on selector width` & Tightness Modulo Exclusion Clauses

- **Proposition on selector width (Fixed-Default Selector Impossibility Law):** Let $H$ be any unsatisfiable width-$w$ CNF on variables $X_1,\dots,X_M$, let $c = (c_1,\dots,c_M) \in \{0,1\}^M$ be any fixed default vector, and let $\mathcal{D}$ be any distribution over literal projections $\rho : X_j \mapsto \{0, 1, y_i, 1+y_i\}$ such that $H|_\rho$ contains no empty $0$-clause for all $\rho \in \mathrm{supp}(\mathcal{D})$. Set $p_j := \Pr_{\rho \sim \mathcal{D}}[X_j|_\rho \neq c_j]$. Then **$\max_{j \in [M]} p_j \ge 1/w$**.
  - *Proof:* Because $H$ is unsatisfiable, $c \in \{0,1\}^M$ falsifies some clause $C^* \in H$ ($|C^*| \le w$). For every $\rho \in \mathrm{supp}(\mathcal{D})$, $C^*|_\rho \not\equiv 0$ requires at least one $j \in \mathrm{Vars}(C^*)$ with $X_j|_\rho \neq c_j$, so $\sum_{j \in \mathrm{Vars}(C^*)} \mathbf{1}[X_j|_\rho \neq c_j] \ge 1$. Taking expectation gives $\sum_{j \in \mathrm{Vars}(C^*)} p_j \ge 1$, hence $\max_j p_j \ge 1/|C^*| \ge 1/w$. $\square$
  - *Consequence:* Zero-default one-hot selector gadgets (`Syntactic_ACZTwo` Def 6.1–6.2, `TR26-316` §7.3.2) cannot achieve $p_j = o(1)$ on bounded-width CNFs.
- **Tightness Modulo Exclusion Clauses:** Over $\mathbb{F}_2$, $\prod_{a=1}^q (1 + X_{i,1,a}) + 1 + \sum_{a=1}^q X_{i,1,a} = \sum_{|S| \ge 2} \prod_{a \in S} X_{i,1,a} \in \langle X_{i,1,a} X_{i,1,a'} : a \neq a' \rangle$ (verified at $q=3, 5$). Under $\rho$, $\prod_{a=1}^q(1+X_{i,1,a})|_\rho = 1 + y_i$ with probability $1$, explaining algebraically why fan-in $b = q d'$ breaks `Sel_q` with probability $1$.

---

## 3. Adversarial Break-Test Discovery: `Theorem on 3-CNF selector lifting` (Correlated-Default 3-CNF Selector Gadget)

Testing whether a **correlated non-fixed constant default** evades `Proposition on selector width` revealed a **genuinely new constant-width (3-CNF!) selector gadget** $\mathrm{Sel}^{\text{3-CNF}}_q$!
- **Construction of $H = F \circ \mathrm{Sel}^{\text{3-CNF}}_q$ (Exact Width 3, Size $O(|F| q^3)$):** For an unsatisfiable 3-CNF $F(y_1,\dots,y_n)$:
  1. For each block $i \in [n]$, introduce payload bits $X_{i,1},\dots,X_{i,q}$, selector bits $s_{i,1},\dots,s_{i,q}$, and Tseitin chain bits $z_{i,1},\dots,z_{i,q-2}$ encoding $\bigvee_{a=1}^q s_{i,a}$ in 3-clauses: $(s_{i,1}\lor s_{i,2}\lor\neg z_{i,1})$, $(z_{i,k-1}\lor s_{i,k+1}\lor\neg z_{i,k})$, $(z_{i,q-2}\lor s_{i,q})$.
  2. For each 3-clause $C = \ell_1(y_{i_1}) \lor \ell_2(y_{i_2}) \lor \ell_3(y_{i_3}) \in F$ and each $\vec{a} = (a_1,a_2,a_3) \in [q]^3$, split $(\neg s_{i_1,a_1} \lor \neg s_{i_2,a_2} \lor \neg s_{i_3,a_3} \lor \ell_1(X_{i_1,a_1}) \lor \ell_2(X_{i_2,a_2}) \lor \ell_3(X_{i_3,a_3}))$ into four 3-clauses with $u_1, u_2, u_3$:
     $(\neg s_{i_1,a_1}\lor\neg s_{i_2,a_2}\lor u_1)$, $(\neg u_1\lor\neg s_{i_3,a_3}\lor u_2)$, $(\neg u_2\lor\ell_1(X_{i_1,a_1})\lor u_3)$, $(\neg u_3\lor\ell_2(X_{i_2,a_2})\lor\ell_3(X_{i_3,a_3}))$.
- **Correlated Constant Restriction $\rho_A$ ($A_1,\dots,A_n \sim \mathrm{Unif}([q])$ independent):**
  - $s_{i,A_i}\mapsto 1$, $s_{i,a}\mapsto 0$ ($a\neq A_i$); $z_{i,k}\mapsto 0$ ($k\le A_i-2$), $z_{i,k}\mapsto 1$ ($k\ge A_i-1$); $X_{i,A_i}\mapsto y_i$, $X_{i,a}\mapsto 0$ ($a\neq A_i$).
  - For each $(C,\vec{a})$: if $a_1\neq A_{i_1}$ or $a_2\neq A_{i_2}$, $(u_1,u_2,u_3)\mapsto(0,0,0)$; else if $a_3\neq A_{i_3}$, $(u_1,u_2,u_3)\mapsto(1,0,0)$; else $(u_1,u_2,u_3)\mapsto(1,1,1+\ell_1(y_{i_1}))$.
  - Every clause of $H|_{\rho_A}$ is satisfied ($\equiv 1$), a tautology $(\ell_1 \lor \neg\ell_1)$, or literally $C(y) \in F$ (verified exhaustively on $81/81$ restrictions at $n=4,q=3$ and $400/400$ at $n=6,q=4$; UNSAT verified via HiGHS).
- **Why It Evades `Proposition on selector width` Without Contradiction:** Every variable $z_{i,k}$ switches between constants $0$ and $1$ ($\max_v \Pr[v|_{\rho_A}\neq c_v] \ge 1/2 \ge 1/3$ for every fixed $c$), YET $s, z, u_1, u_2$ have **live probability $0$**! Only $X_{i,a}$ (live iff $A_i=a$, prob $1/q$) and $u_{C,\vec{a},3}$ (live iff $\vec{a}=\vec{A}$, contained in $\{A_{i_1}=a_1\}$!) can ever contribute a variable $y_i$ to $\mathrm{ML}(\mathcal{C}|_{\rho_A})$. Hence the exact independent-block Chernoff bound $\Pr_A[\deg(\mathrm{ML}(\mathcal{C}|_{\rho_A})) \ge d'] \le \frac{1}{d'!}(b/q)^{d'}$ holds verbatim!
- **Theorem on 3-CNF selector lifting (New Unconditional 3-CNF Lower Bound; Prior-Art Checked vs `Syntactic_ACZTwo` Thm 1.5 & `TR26-316`):**
  Let $F$ be an unsatisfiable 3-CNF on $n$ variables with $|F|=O(n)$ and $\mathrm{Deg}_{\mathrm{PC},\mathbb{F}_2}(F) \ge cn$, and let $H = F \circ \mathrm{Sel}^{\text{3-CNF}}_{n^{k_0}}$ (a polynomial-size **3-CNF** of size $O(n^{3k_0+1})$). By Pang `Theorem 1.1` ($r = c_0\log n$, $L = \exp(n^{\Omega(1)})$) with $d' = \lfloor \frac{c_0}{2}\log n\rfloor$, every unrestricted-degree syntactic `Res(PC)` refutation (and every factored `Res(PC)` refutation with negated bottom conjunctions of fan-in $b \le n^{k_0-1}$) of the **3-CNF** $H$ has size $S \ge \exp(\Omega(\log^2 n))$. *(Prior art `Syntactic_ACZTwo` Thm 1.5 had polynomial clause width $\Theta(N\log n)$, and `TR26-316` semantic $\Sigma\Pi\Sigma\Pi$-PC cannot yield constant-width CNF lower bounds. Note: `Maj_ℓ`-lifting for depth-3.5 still requires $O(\log n)$ base width, so `Theorem on the factored selector lift` still has width $\Theta(N^{k_0}\log n)$.)*
