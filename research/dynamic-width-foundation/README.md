# Dynamic width of 3-colorability: Lean foundation

This branch publishes a replayable Lean development related to Atserias,
Dawar, and Verbitsky, [*On the dynamic width of the 3-colorability problem*](https://arxiv.org/abs/1312.5937).

## Checked results

`Core.lean` defines finite undirected loopless graphs, the triangle target
`K3`, existential-positive graph formulas, partial colorings, and finite
extension strategies. It proves:

- 3-colorability is equivalent to existence of a graph homomorphism into
  `K3`; existential-positive formulas are homomorphism-preserved, and the
  canonical homomorphism sentence characterizes maps from any finite source
  graph;
- every non-3-colorable finite graph has such a canonical separator when one
  variable name per source vertex is allowed;
- a width-`k` extension strategy exists exactly when Duplicator survives every
  finite horizon in the corresponding 3-coloring game; the least strategy
  refutation width is therefore characterized by a finite-round Spoiler win;
- finite-round survival transfers along graph homomorphisms and from a graph
  to any graph on the same vertices with fewer edges;
- a surviving width-`k` strategy preserves existential-positive formulas
  using `k` variable names from the source graph to `K3`. In particular, a
  `k`-variable separator implies strategy-side consistency width at most `k`;
- the strategy-side versions of both independence-number upper bounds in
  Theorem 5.2, their combined bound, and the `floor(3n/4)+1` corollary;
- every complete graph has a width-three extension strategy, while `K4` is
  non-3-colorable and has strategy-side consistency width exactly four.

The finite strategy parameter is defined in this development. The reverse
bounded-variable logic/game implication, which would identify it with the
paper's exact `W(G)`, is not proved here. The paper's linear worst-case lower
bound, girth bound, and planar `Theta(sqrt n)` result are also outside this
formalization. No P-versus-NP separation is claimed.

## Replay

The source uses Lean 4.36.0 and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lean/`. From the
repository's `lean/` directory, run:

```sh
lake env lean ../research/dynamic-width-foundation/Core.lean
```

The command completed with exit code 0 and no Lean warnings. `Core.lean`
contains no `sorry` and declares no project axioms.
