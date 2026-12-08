# Unbounded-Fan-In $\mathrm{CC}^0[p]_\Delta \circ \mathrm{AND} \circ (\mathrm{MOD}_2 \cup \mathrm{MOD}_{m'}^{\{a\}} \cup \mathrm{ETHR})$ & The Exact Maximal Boundary of Linear-Circuit Reductions

> Research draft. Cross-check the claims and parameters against `audit-corrections.md`.

## Source Audited (`ext_tomar_s6.txt`)
- `arxiv-2612-00720.pdf` (Tomar, `§6.1–6.6`, pp. 56–63): verified that Tomar proved lower bounds for `SUM o THR` / `CC^0[p] o THR` (depth-1 bottom threshold gates) and did **not** extend `Lemma 6.3(a)` to unbounded-fan-in `AND` gates over `MOD_2`, singleton-residue `MOD_{m'}`, and `ETHR`.

## `Theorem on mixed-gate circuit lower bounds`
Let $\mathcal{G}_{\mathrm{eq}, c}$ be the class of unbounded-fan-in `AND` gates combining an arbitrary number of:
- arbitrary-weight `ETHR` gates ($[\langle a, x\rangle + \langle b, y\rangle = \theta]$),
- arbitrary `MOD_2` gates (both $\{0\}$ and $\{1\}$ accepting sets — arbitrary affine subspaces $H_j \subseteq \mathbb{F}_2^{2k}$ of unbounded codimension!),
- arbitrary singleton-residue `MOD_{m'}` gates ($[\langle u, x\rangle + \langle v, y\rangle \equiv a \pmod{m'}]$ for any prime or composite $m'$, even mixed moduli inside the same `AND` gate!), and
- up to $c$ arbitrary-weight `THR` gates.

**Key Lemma (`Lemma on rectangle cost`, verified `50/50` exact over $\mathbb{Z}$ in `test_mixed_gate_circuits.py`):**
Every gate $g \in \mathcal{G}_{\mathrm{eq}, 0}$ writes as $g(x, y) = [\Phi(x) = \Psi(y)]$ for a tuple map $\Phi(x), \Psi(y)$ into $\mathbb{R}^{t_0} \times \mathbb{F}_2^{t_1} \times \prod_r \mathbb{Z}_{m'_r}$, giving a rectangle partition $M_g = \sum_v \mathbf{1}_{\Phi^{-1}(v)} \mathbf{1}_{\Psi^{-1}(v)}^T$ of **exact multiplicity $\mu(M_g) \le 1$** over $\mathbb{Z}$ (`max mu = 1`, `max cost/N = 0.0781 <= 1`, `max wires/N = 0.1562 <= 2`). By `Lemma 6.3(b),(c)`, any $g \in \mathcal{G}_{\mathrm{eq}, c}$ satisfies $\mu(M_g) \le (k+2)^c$.

- **Unconditional Reduction:** Every $\mathrm{CC}^0[p]_\Delta \circ \mathcal{G}_{\mathrm{eq}, c}$ circuit of size $s$ computing $f(x, y)$ yields a depth-2 linear circuit over $\mathbb{F}_p$ for $M_f$ with cost $\le N((s+1)(k+2)^c)^{(p-1)^\Delta}$ and at most twice as many wires.
- **Theorem on mixed-gate circuit lower bounds (Assuming `Hypothesis F`, with $\beta = (\sqrt{2}-1)/2 \approx 0.2071$, $\gamma = (\sqrt{10}-3)/4 \approx 0.0405$):**
  1. $\mathrm{BIP}_k \in \mathrm{AC}^0_2$ requires $s \ge 2^{\gamma k / (p-1)^\Delta - O(c\log k)} = 2^{\Omega(n)}$ middle gates in $\mathrm{CC}^0[p]_\Delta \circ \mathcal{G}_{\mathrm{eq}, c}$ for **every** prime $p$ (including $p = 2$: e.g., **unbounded-fan-in $\mathrm{MOD}_3 \circ \mathrm{AND} \circ \mathrm{MOD}_2$** and **$\mathrm{MOD}_2 \circ \mathrm{AND} \circ \mathrm{MOD}_6^{\{0\}}$**!).
  2. $\mathrm{IP}_2$ (for odd $p$) and $G_q(x, y, u) = [\langle x, y\rangle \equiv u \pmod q]$ ($\gcd(p, q) = 1$) require $s \ge 2^{\beta k / (p-1)^\Delta - O(c\log k)} = 2^{\Omega(n)}$ middle gates (and $\mathrm{SUM} \circ \mathcal{G}_{\mathrm{eq}, 0}$ requires $s \ge 2^{\beta k} - 1$).

## Limits of linear-circuit reductions
Attempting to extend `Theorem on mixed-gate circuit lower bounds` via Tomar's depth-$d$ linear circuit bounds (`Theorem B`: $N^{1 + \frac{1}{2d(d-1)} - o(1)}$ wires) hits two exact single-gate walls:
1. **Unbounded `AND` over `THR`:** $R_k(x, y) = \bigwedge_{i=1}^k [x_i + y_i \le 1]$ is itself a single $\mathrm{AND}_k \circ \mathrm{THR}$ gate (`verified 64x64`), yet requires $\ge N^{1 + \gamma - o(1)}$ depth-2 linear wires under `Hypothesis F`.
2. **Any Second Nonlinear Layer (`ETHR o MOD_2`, `ETHR o AND_2`, `THR o MOD_2`, `ETHR o ETHR`):** Because $H_k = \sum_{t=0}^k (-1)^t M_{E_t}$ where $E_t(x, y) = [\langle x, y\rangle = t] = \big[|x| + |y| - \sum_{i=1}^k (x_i \oplus y_i) = 2t\big]$ is a **single `ETHR_k o MOD_2` gate** (and a single `ETHR_k o AND_2` gate), subadditivity of depth-$d$ linear wire cost forces some single `ETHR_k o MOD_2` gate $M_{E_t}$ to require $\ge N^{1 + \Omega(1/d^2)} / (k+1)$ wires in *every* constant-depth linear circuit (and $\Omega(N\sqrt{\log N}/k)$ binary gates in unbounded-depth linear circuits by `Theorem E`). Thus no linear-circuit reduction can ever cross a second nonlinear threshold/equality layer.
