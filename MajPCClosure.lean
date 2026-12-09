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
    weight * C.card < scale * ((C.biUnion S) \ (T ∪ A.biUnion S)).card := by
  have hStrict : A ⊂ A ∪ C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    obtain ⟨j, hj⟩ := hC
    intro heq
    have ha : j ∈ A ∪ C := Finset.mem_union.mpr (Or.inr hj)
    rw [← heq] at ha
    exact Finset.disjoint_left.mp hDis ha hj
  have hCover : covered S T (A ∪ C) =
      ((C.biUnion S) \ (T ∪ A.biUnion S)) ∪ covered S T A := by
    ext v
    simp only [covered, Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff]
    grind
  have hParts : Disjoint ((C.biUnion S) \ (T ∪ A.biUnion S)) (covered S T A) := by
    apply Finset.disjoint_left.mpr
    intro v hv hvA
    obtain ⟨j, hj, hs⟩ := Finset.mem_biUnion.mp hvA
    exact (Finset.mem_sdiff.mp hv).2
      (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, (Finset.mem_sdiff.mp hs).1⟩)))
  have h := hMax (A ∪ C) hStrict hCap
  rw [Finset.card_union_of_disjoint hDis, hCover, Finset.card_union_of_disjoint hParts,
    Nat.mul_add, Nat.mul_add] at h
  omega

#print axioms extension_expands

end MajPCClosure
