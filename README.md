# Majority substitution and Polynomial Calculus

## Draft for the not-equal lead

Is there an active question where an all-fields Polynomial Calculus degree lower bound for majority constraints would fit? The proposed parent result, **Lemma 50-MajPC**, takes odd k and a k-uniform incidence family with |N(B)| ≥ 7k|B|/8 for every nonempty family of at most 2s constraints. Encode each majority constraint against its target bit by its width-(k+1)/2 clauses, with the Boolean axioms. The target conclusion is that over every field and for every target, there is no PC derivation of 1 of degree at most floor((k−2)s/16).

The five base lemmas cover expansion outside a maximal closure, private and disjoint majorities, clause products vanishing under a fixed assignment, and the field-generalized pseudo-reduction criterion. The remaining bridge is to formalize the substitution homomorphism between the nested local ideals, prove compatibility of the chosen normal forms under that substitution, and construct the linear operator satisfying the pseudo-reduction hypotheses. The sixth lemma gives the exact nested-majority CNF for the separate lift. Together the base lower bound and lift are intended to support the draft **Theorem 50-UncondDepth35PCG**, a proof-complexity generator against the specified syntactic depth-3.5 AC⁰[2]-Frege regime. That theorem still needs the lifting argument and its parameter checks.

For two initial desk rows, consider **MAJ-PC-DISJOINT** and **MAJ-PC-CLAUSES**. Their signatures use Mathlib types and require no project definitions.

## Lean statements for review

The headers below are copied from the local proof files. The linked full modules supply all definitions and proof bodies, including the draft PC derivability rules and the custom majority CNF representation. The local replay used the pinned PNP judge image `908cb6fbb3e8` and Lean 4.36.0. Run each file with Lean in that image's Mathlib environment. The files print their theorem axiom dependencies. The requested desk statements and library interfaces would need to be pinned by the lead.

## MAJ-PC-PRIVATE

Existing root proposal `90a63813c80dc22dfa48913fda170520131043c97bbdbbc2b10b9db916d4dbae`.

Finds a private majority from the expansion inequality. [Full proof and definitions](MajPCPeel.lean)

`MajPCPeel.exists_private_majority`

The full proof passed local Lean 4.36.0 verification with zero `sorry` and only `propext`, `Classical.choice`, and `Quot.sound`.

```lean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace MajPCPeel

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

def privateVars (C : Finset ι) (S : ι → Finset V) (P : Finset V) (j : ι) : Finset V :=
  (S j \ P).filter fun v => ∀ i ∈ C, v ∈ S i \ P → i = j

theorem exists_private_majority (C : Finset ι) (S : ι → Finset V) (P : Finset V) (k : ℕ)
    (hk : ∀ j ∈ C, (S j).card ≤ k)
    (h : (3 * k + 1) * C.card < 4 * (C.biUnion fun j => S j \ P).card) :
    ∃ j ∈ C, k / 2 < (privateVars C S P j).card
```

## MAJ-PC-DISJOINT

Existing root proposal `08feedab5a5e4757f7d81192f052cb1e1eefe72fb40e464b8572c72300276a9d`.

Uses the inequality on every nonempty subfamily to obtain pairwise disjoint majorities. [Full proof and definitions](MajPCPeel.lean)

`MajPCPeel.exists_disjoint_majorities`

The full proof passed local Lean 4.36.0 verification with zero `sorry` and only `propext`, `Classical.choice`, and `Quot.sound`.

```lean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace MajPCPeel

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

theorem exists_disjoint_majorities (C : Finset ι) (S : ι → Finset V) (P : Finset V)
    (k : ℕ) (hk : ∀ j ∈ C, (S j).card ≤ k)
    (h : ∀ D ⊆ C, D.Nonempty → (3 * k + 1) * D.card < 4 * (D.biUnion fun j => S j \ P).card) :
    ∃ U : ι → Finset V,
      (∀ j ∈ C, U j ⊆ S j \ P ∧ k / 2 < (U j).card) ∧ (C : Set ι).PairwiseDisjoint U
```

## MAJ-PC-CLAUSES

Existing root proposal `63493919403e919952fa0526c01341d563193919c3459c0087be18711e830dcc`.

Sets those majorities to their target bits while preserving protected variables and makes the clause products vanish. [Full proof and definitions](MajPCPeel.lean)

`MajPCPeel.fixed_assignment_kills_majority_clauses`

The full proof passed local Lean 4.36.0 verification with zero `sorry` and only `propext`, `Classical.choice`, and `Quot.sound`.

```lean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace MajPCPeel

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

theorem fixed_assignment_kills_majority_clauses {R : Type*} [CommRing R]
    (C : Finset ι) (S U : ι → Finset V) (P : Finset V) (k : ℕ) (target : ι → Bool)
    (hk : ∀ j ∈ C, (S j).card ≤ k)
    (hU : ∀ j ∈ C, U j ⊆ S j \ P ∧ k / 2 < (U j).card)
    (hDis : (C : Set ι).PairwiseDisjoint U) (base : V → R) :
    ∃ a : V → R, (∀ v ∈ P, a v = base v) ∧
      (∀ j ∈ C, ∀ v ∈ U j, a v = if target j then 1 else 0) ∧
      ∀ j ∈ C, ∀ L : Finset V, L ⊆ S j → k / 2 < L.card →
        (∏ v ∈ L, if target j then 1 - a v else a v) = 0
```

## MAJ-PC-CLOSURE-EXT

Existing root proposal `0a385aeed775afa651458cc3362b852c00faf2f4d06249abae146198cb500a63`.

Obtains the expansion inequality outside a maximal closure with weight 3k+1 and scale 4. [Full proof and definitions](MajPCClosure.lean)

`MajPCClosure.extension_expands`

The full proof passed local Lean 4.36.0 verification with zero `sorry` and only `propext`, `Classical.choice`, and `Quot.sound`.

```lean
import Mathlib

open Finset

namespace MajPCClosure

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

def covered (S : ι → Finset V) (T : Finset V) (A : Finset ι) : Finset V :=
  A.biUnion (fun j => S j \ T)

theorem extension_expands (S : ι → Finset V) (T : Finset V) (A C : Finset ι)
    (weight scale cap : ℕ) (hC : C.Nonempty) (hDis : Disjoint A C)
    (hCap : (A ∪ C).card ≤ cap)
    (hMax : ∀ B : Finset ι, A ⊂ B → B.card ≤ cap →
      weight * B.card + scale * (covered S T A).card <
        weight * A.card + scale * (covered S T B).card) :
    weight * C.card < scale * ((C.biUnion S) \ (T ∪ A.biUnion S)).card
```

## PC-PSEUDO-FIELD

Existing root proposal `b7e8b1a32e978d4f1da7859bd6d85608929dcfd62da9775354d8ab3ccdcca31e`.

Turns a suitable operator into a degree lower bound in the draft field-parameterized PC calculus. [Full proof and definitions](MajPCField.lean)

`MajPCField.not_pcRefutable_of_pseudoReduction`

The full proof passed local Lean 4.36.0 verification with zero `sorry` and only `propext`, `Classical.choice`, and `Quot.sound`.

```lean
import Mathlib

namespace MajPCField

open MvPolynomial

inductive PCDerivable {σ K : Type*} [Field K] (F : Set (MvPolynomial σ K)) (D : ℕ) :
    MvPolynomial σ K → Prop
  | ax {p} (hp : p ∈ F) (hdeg : p.totalDegree ≤ D) : PCDerivable F D p
  | zero : PCDerivable F D 0
  | add {p q} (hp : PCDerivable F D p) (hq : PCDerivable F D q) : PCDerivable F D (p + q)
  | smul (a : K) {p} (hp : PCDerivable F D p) : PCDerivable F D (a • p)
  | mulX (j : σ) {p} (hp : PCDerivable F D p) (hdeg : (X j * p).totalDegree ≤ D) :
    PCDerivable F D (X j * p)

def PCRefutable {σ K : Type*} [Field K] (F : Set (MvPolynomial σ K)) (D : ℕ) : Prop :=
  PCDerivable F D 1
theorem not_pcRefutable_of_pseudoReduction {σ K : Type*} [Field K]
    {F : Set (MvPolynomial σ K)} {D : ℕ}
    (R : MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
    (hax : ∀ f ∈ F, f.totalDegree ≤ D → R f = 0)
    (hmul : ∀ (v : σ) (a : σ →₀ ℕ), a.degree + 1 ≤ D →
      R (X v * monomial a 1) = R (X v * R (monomial a 1)))
    (hone : R 1 ≠ 0) :
    ¬ PCRefutable F D := by
  -- The multiplication rule extends from monomials to linear combinations of them.
  have hsum : ∀ (v : σ) (s : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → K),
      (∀ a ∈ s, a.degree + 1 ≤ D) →
      R (X v * ∑ a ∈ s, c a • monomial a 1) =
        R (X v * R (∑ a ∈ s, c a • monomial a 1)) := by
    intro v s c hs
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
    exact Finset.sum_congr rfl fun a ha => by rw [hmul v a (hs a ha)]
  have key : ∀ {p : MvPolynomial σ K}, PCDerivable F D p → R p = 0 := by
    intro p h
    induction h with
    | ax hp hdeg => exact hax _ hp hdeg
    | zero => exact map_zero R
    | add _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
    | smul c _ ih => rw [map_smul, ih, smul_zero]
    | @mulX j p _ hdeg ih =>
      by_cases hp0 : p = 0
      · rw [hp0, mul_zero, map_zero]
      · have hdeg' : p.totalDegree + 1 ≤ D := by
          rw [totalDegree_mul_of_isDomain (X_ne_zero j) hp0, totalDegree_X] at hdeg
          omega
        have hp : p = ∑ a ∈ p.support, p.coeff a • monomial a (1 : K) := by
          conv_lhs => rw [p.as_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_monomial, smul_eq_mul, mul_one]
        have hs : ∀ a ∈ p.support, a.degree + 1 ≤ D := by
          intro a ha
          have h1 : a.degree ≤ p.totalDegree := le_totalDegree ha
          omega
        have h2 := hsum j p.support (fun a => p.coeff a) hs
        rw [← hp, ih, mul_zero, map_zero] at h2
        exact h2
  intro href
  exact hone (key href)

theorem not_pcRefutable_of_pseudoReduction {σ K : Type*} [Field K]
    {F : Set (MvPolynomial σ K)} {D : ℕ}
    (R : MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
    (hax : ∀ f ∈ F, f.totalDegree ≤ D → R f = 0)
    (hmul : ∀ (v : σ) (a : σ →₀ ℕ), a.degree + 1 ≤ D →
      R (X v * monomial a 1) = R (X v * R (monomial a 1)))
    (hone : R 1 ≠ 0) :
    ¬ PCRefutable F D
```

## MAJ-SUB-CNF

Existing root proposal `956e3e826893c02f3bf2b98b9f376d2bd4c9f7bd332d44077f16f3f42ab94f36`.

Supplies the per-output CNF for the separate majority lifting stage. [Full proof and definitions](MajorityCNF.lean)

`MajorityCNF.onInputs_exact`

The full proof passed local Lean 4.36.0 verification with zero `sorry` and only `propext`, `Classical.choice`, and `Quot.sound`.

```lean
import Mathlib

open Finset

namespace MajorityCNF

def halfUp (n : ℕ) : ℕ := n / 2 + 1

def Sized (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard (halfUp n))

instance (n) : Fintype (Sized n) := by unfold Sized; infer_instance

def sz {n} (a : Sized n) : Finset (Fin n) := a.val

abbrev Index (k l : ℕ) := Σ a : Sized k, ↥(sz a) → Sized l

def rowEmb {k l : ℕ} (i : Fin k) : Fin l ↪ Fin k × Fin l :=
  ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩

def support {k l} (a : Index k l) : Finset (Fin k × Fin l) :=
  univ.biUnion fun i : ↥(sz a.1) => (sz (a.2 i)).map (rowEmb i.val)

noncomputable def clauses (k l : ℕ) : Finset (Finset (Fin k × Fin l)) := by
  classical
  exact univ.image support

def majority {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (halfUp n ≤ (univ.filter fun i => x i = true).card)

noncomputable def onInputs {k l : ℕ} {V : Type*} (e : (Fin k × Fin l) ↪ V) :
    Finset (Finset V) :=
  (clauses k l).map (Finset.mapEmbedding e).toEmbedding

theorem onInputs_exact {k l : ℕ} {V : Type*}
    (e : (Fin k × Fin l) ↪ V) (hk : k % 2 = 1) (hl : l % 2 = 1)
    (x : V → Bool) (t : Bool) :
    ((∀ c ∈ onInputs e, ∃ v ∈ c, x v = t) ↔
      majority (fun i => majority fun j => x (e (i,j))) = t) ∧
    (onInputs e).card = Nat.choose k (halfUp k) * Nat.choose l (halfUp l) ^ halfUp k ∧
    (∀ c ∈ onInputs e, c.card = halfUp k * halfUp l ∧
      ∀ v ∈ c, v ∈ Set.range e)
```
