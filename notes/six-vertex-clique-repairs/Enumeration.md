# An unrestricted search through 20 gates

The finite problem is four-clique detection on six labeled vertices with exactly twelve edges. The earlier 26-gate construction gives an upper bound. This enumeration tests the other end of the interval and can be replayed with Python 3.12 and the standard library.

```sh
python enumerate_circuits.py 18 19 20
```

**Why enumerate perfect matchings?** There are three missing edges. A four-clique exists exactly when the missing edges can be covered by two vertices. Two incident missing edges can be covered together, leaving one more edge to cover. Three disjoint edges require three vertices. Therefore the De Morgan dual of the clique test is perfect-matching detection on the layer of exactly three missing edges. Swapping every AND for OR and every OR for AND preserves circuit size. The enumeration evaluates all 15 matching rows and all 440 nonmatching rows.

**The gate budget.** Start with the 15 raw edge signals. Each is necessary. Given any edge, take a perfect matching containing it and replace that edge by a different edge outside the matching. Only the chosen pin changes from one on the positive row to zero on the negative row. A monotone circuit that omits the pin would give inconsistent answers on these two rows.

Remove unused gates and evaluate an output circuit in topological order. At each gate, replace its two input signals by the result, retaining either operand if a later gate uses it. If the step retains zero, one, or two operands, the number of live signals changes by minus one, zero, or one respectively. A circuit ending with one live signal after at most 20 gates can therefore retain operands at most six times in total. The program tracks this allowance and enumerates every choice of input pair, operation, and retention pattern up to symmetry.

**When a state can be discarded.** Every positive–negative pair must have a live signal equal to one on the positive row and zero on the negative row. AND and OR cannot recover that distinction once it is lost. To check a transition, it suffices to test pairs distinguished solely by one retired operand, or solely by the two retired operands together. The search memoizes the set of live truth columns and remaining allowance. Vertex permutations preserving a state identify equivalent choices of operands.

A gate equal to an existing column on the promised inputs can be bypassed. Constant columns can be propagated away. A gate equal to zero on every positive row may also be replaced by zero throughout. This preserves every positive and can only decrease outputs on negatives. All three simplifications preserve the existence of a no-larger circuit. The search gives a computational lower bound. The accompanying Lean file proves the distinct single-branch result.

**Controls.** The script checks all nine monotone three-input functions depending on every pin, at caps one through four. The reference is a breadth-first enumeration that keeps every intermediate column available. Four-vertex matching supplies an additional negative control at four gates and a positive control at five. Two implementations with different edge orderings and symmetry handling were run on the six-vertex promise.

**Results.** This script visited 893 states at cap 18, 28,167 at cap 19, and 1,028,261 at cap 20. All three runs finished without a witness. A second implementation visited 1,027,335 states at cap 20 and reached the same result. The numbers count memoized states and depend on which representatives the implementation explores. Together with the checked 26-gate witness, the computational interval for the minimum is 21 through 26 inclusive.
