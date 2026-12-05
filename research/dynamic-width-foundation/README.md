# Dynamic width of 3-colorability: Lean foundation

This branch publishes a replayable, limited Lean development related to
Atserias, Dawar, and Verbitsky, [*On the dynamic width of the 3-colorability
problem*](https://arxiv.org/abs/1312.5937).

## Checked results

`Core.lean` defines the triangle graph `K3` and proves that 3-colorability is
equivalent to a graph homomorphism into `K3`. It defines finite families of
partial proper colorings closed under restriction and extension, and proves:

- surviving strategies are monotone downward in width;
- a strategy survives at width `|V|` exactly when the graph is 3-colorable;
- for each non-3-colorable graph, a least refuting strategy width exists, is
  at most `|V|`, and every larger width is refuting too.

The width is defined from this finite strategy system. This branch does not
formalize its equivalence to the paper's exact `W(G)` definition, the
obstruction/treewidth characterization, or the paper's linear, girth,
independence-number, or planar bounds. It proves no P-versus-NP separation.

## Replay

The source targets Lean 4.36.0 and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lean/`. From that
directory, run:

```sh
lake env lean ../research/dynamic-width-foundation/Core.lean
```

This file compiled with exit code 0 and no warnings in the pinned project.
It contains no `sorry` and declares no axioms.
