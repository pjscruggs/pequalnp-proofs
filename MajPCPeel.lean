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

theorem exists_private_gt (C : Finset ι) (S : ι → Finset V) (P : Finset V) (k q : ℕ)
    (hk : ∀ j ∈ C, (S j).card ≤ k)
    (hExpand : (k + q) * C.card < 2 * (C.biUnion (fun j => S j \ P)).card) :
    ∃ j ∈ C, q < (privateVars C S P j).card := by
  classical
  let A : ι → Finset V := fun j => S j \ P
  let N := C.biUnion A
  let D : V → Finset ι := fun v => C.filter (fun j => v ∈ A j)
  let U := N.filter fun v => (D v).card = 1
  have hDouble : ∑ v ∈ N, (D v).card = ∑ j ∈ C, (A j).card := by
    simp only [D, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hv => ⟨Finset.mem_biUnion.mpr ⟨j, hj, hv⟩, hv⟩⟩
  have hTotal : (∑ j ∈ C, (A j).card) ≤ k * C.card := by
    calc
      _ ≤ ∑ j ∈ C, k := Finset.sum_le_sum fun j hj =>
        (Finset.card_le_card Finset.sdiff_subset).trans (hk j hj)
      _ = _ := by simp [Nat.mul_comm]
  have hUnique : U ⊆ C.biUnion (privateVars C S P) := by
    intro v hv
    have hvD : (D v).card = 1 := (Finset.mem_filter.mp hv).2
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hvD
    have hjD : j ∈ D v := by rw [hj]; simp
    obtain ⟨hjC, hjA⟩ := Finset.mem_filter.mp hjD
    refine Finset.mem_biUnion.mpr ⟨j, hjC, Finset.mem_filter.mpr ⟨hjA, ?_⟩⟩
    intro i hi hvi
    have hiD : i ∈ D v := Finset.mem_filter.mpr ⟨hi, hvi⟩
    simpa [hj] using hiD
  have hUsub : U ⊆ N := Finset.filter_subset _ _
  have hSumU : (∑ v ∈ N, if v ∈ U then 1 else 0) = U.card := by
    rw [← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hUsub]
    simp
  have hCount : 2 * N.card ≤ (∑ v ∈ N, (D v).card) + U.card := by
    calc
      _ = ∑ v ∈ N, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ N, ((D v).card + if v ∈ U then 1 else 0) := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
        have hPos : 0 < (D v).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hvj⟩⟩
        by_cases hOne : (D v).card = 1
        · have hMem : v ∈ U := Finset.mem_filter.mpr ⟨hv, hOne⟩
          simp [hMem, hOne]
        · simp only [show v ∉ U by exact fun h => hOne (Finset.mem_filter.mp h).2,
            ite_false, Nat.add_zero]
          omega
      _ = _ := by rw [Finset.sum_add_distrib, hSumU]
  by_contra! hNone
  have hBoundU : U.card ≤ q * C.card := calc
    _ ≤ (C.biUnion (privateVars C S P)).card := Finset.card_le_card hUnique
    _ ≤ ∑ j ∈ C, (privateVars C S P j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ C, q := Finset.sum_le_sum hNone
    _ = _ := by simp [Nat.mul_comm]
  have hBound : 2 * N.card ≤ (k + q) * C.card := calc
    _ ≤ (∑ v ∈ N, (D v).card) + U.card := hCount
    _ ≤ k * C.card + q * C.card := by
      rw [hDouble]
      exact Nat.add_le_add hTotal hBoundU
    _ = _ := (Nat.add_mul ..).symm
  exact (not_lt_of_ge hBound) hExpand

theorem exists_disjoint_cores (C : Finset ι) (S : ι → Finset V) (P : Finset V) (k q : ℕ)
    (hk : ∀ j ∈ C, (S j).card ≤ k)
    (hExpand : ∀ D ⊆ C, D.Nonempty →
      (k + q) * D.card < 2 * (D.biUnion (fun j => S j \ P)).card) :
    ∃ U : ι → Finset V,
      (∀ j ∈ C, U j ⊆ S j \ P ∧ q < (U j).card) ∧ (C : Set ι).PairwiseDisjoint U := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hC : C.Nonempty
    · obtain ⟨j, hjC, hjBig⟩ := exists_private_gt C S P k q hk (hExpand C (by rfl) hC)
      let D := C.erase j
      have hDC : D ⊆ C := Finset.erase_subset _ _
      have hDj : j ∉ D := Finset.notMem_erase _ _
      obtain ⟨U, hU, hDis⟩ := ih D (Finset.erase_ssubset hjC)
        (fun i hi => hk i (hDC hi))
        (fun E hED hE => hExpand E (hED.trans hDC) hE)
      let W : ι → Finset V := fun i => if i = j then privateVars C S P j else U i
      have hSep (i : ι) (hi : i ∈ D) : Disjoint (privateVars C S P j) (U i) := by
        apply Finset.disjoint_left.mpr
        intro v hv hvU
        have hvA := (hU i hi).1 hvU
        have hEq := (Finset.mem_filter.mp hv).2 i (hDC hi) hvA
        exact hDj (hEq ▸ hi)
      refine ⟨W, ?_, ?_⟩
      · intro i hi
        by_cases hij : i = j
        · subst i
          have hSub : privateVars C S P j ⊆ S j \ P :=
            fun _ hv => (Finset.mem_filter.mp hv).1
          simpa only [W, ite_eq_left rfl] using And.intro hSub hjBig
        · have hiD : i ∈ D := Finset.mem_erase.mpr ⟨hij, hi⟩
          simpa only [W, ite_eq_right hij] using hU i hiD
      · intro a ha b hb hab
        change Disjoint (W a) (W b)
        by_cases haj : a = j
        · subst a
          have hbj : b ≠ j := Ne.symm hab
          have hbD : b ∈ D := Finset.mem_erase.mpr ⟨hbj, hb⟩
          simpa only [W, ite_eq_left rfl, ite_eq_right hbj] using hSep b hbD
        · have haD : a ∈ D := Finset.mem_erase.mpr ⟨haj, ha⟩
          by_cases hbj : b = j
          · subst b
            simpa only [W, ite_eq_left rfl, ite_eq_right haj] using (hSep a haD).symm
          · have hbD : b ∈ D := Finset.mem_erase.mpr ⟨hbj, hb⟩
            simpa only [W, ite_eq_right haj, ite_eq_right hbj] using hDis haD hbD hab
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hC
      subst C
      exact ⟨fun _ => ∅, by simp, by simp⟩

theorem clause_product_eq_zero {R : Type*} [CommMonoidWithZero R]
    (S U L : Finset V) (f : V → R) (hU : U ⊆ S) (hL : L ⊆ S)
    (hLarge : S.card < U.card + L.card) (hZero : ∀ v ∈ U, f v = 0) :
    (∏ v ∈ L, f v) = 0 := by
  classical
  by_contra hProd
  have hDis : Disjoint U L := by
    apply Finset.disjoint_left.mpr
    intro v hvU hvL
    exact hProd (Finset.prod_eq_zero hvL (hZero v hvU))
  have hBound := Finset.card_le_card (Finset.union_subset hU hL)
  rw [Finset.card_union_of_disjoint hDis] at hBound
  exact (not_lt_of_ge hBound) hLarge

private theorem expansion_for_half {k n u : ℕ}
    (h : (3 * k + 1) * n < 4 * u) : (k + k / 2) * n < 2 * u := by
  by_contra! hWeak
  have hFactor : 2 * (k + k / 2) ≤ 3 * k + 1 := by omega
  have hScaled := Nat.mul_le_mul_right n hFactor
  rw [Nat.mul_assoc] at hScaled
  omega

theorem exists_private_majority (C : Finset ι) (S : ι → Finset V) (P : Finset V) (k : ℕ)
    (hk : ∀ j ∈ C, (S j).card ≤ k)
    (h : (3 * k + 1) * C.card < 4 * (C.biUnion fun j => S j \ P).card) :
    ∃ j ∈ C, k / 2 < (privateVars C S P j).card :=
  exists_private_gt C S P k (k / 2) hk (expansion_for_half h)

theorem exists_disjoint_majorities (C : Finset ι) (S : ι → Finset V) (P : Finset V)
    (k : ℕ) (hk : ∀ j ∈ C, (S j).card ≤ k)
    (h : ∀ D ⊆ C, D.Nonempty → (3 * k + 1) * D.card < 4 * (D.biUnion fun j => S j \ P).card) :
    ∃ U : ι → Finset V,
      (∀ j ∈ C, U j ⊆ S j \ P ∧ k / 2 < (U j).card) ∧ (C : Set ι).PairwiseDisjoint U :=
  exists_disjoint_cores C S P k (k / 2) hk
    (fun D hDC hD => expansion_for_half (h D hDC hD))

theorem fixed_assignment_kills_majority_clauses {R : Type*} [CommRing R]
    (C : Finset ι) (S U : ι → Finset V) (P : Finset V) (k : ℕ) (target : ι → Bool)
    (hk : ∀ j ∈ C, (S j).card ≤ k)
    (hU : ∀ j ∈ C, U j ⊆ S j \ P ∧ k / 2 < (U j).card)
    (hDis : (C : Set ι).PairwiseDisjoint U) (base : V → R) :
    ∃ a : V → R, (∀ v ∈ P, a v = base v) ∧
      (∀ j ∈ C, ∀ v ∈ U j, a v = if target j then 1 else 0) ∧
      ∀ j ∈ C, ∀ L : Finset V, L ⊆ S j → k / 2 < L.card →
        (∏ v ∈ L, if target j then 1 - a v else a v) = 0 := by
  classical
  let a : V → R := fun v =>
    if h : ∃ j ∈ C, v ∈ U j then
      if target (Classical.choose h) then 1 else 0
    else base v
  have ha (j : ι) (hj : j ∈ C) (v : V) (hv : v ∈ U j) :
      a v = if target j then 1 else 0 := by
    have h : ∃ i ∈ C, v ∈ U i := ⟨j, hj, hv⟩
    have hc := Classical.choose_spec h
    have he : Classical.choose h = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hDis hc.1 hj hn) hc.2 hv
    simp only [a, dite_eq_left h, he]
  refine ⟨a, ?_, ha, ?_⟩
  · intro v hvP
    have hNo : ¬ ∃ j ∈ C, v ∈ U j := by
      rintro ⟨j, hj, hvU⟩
      exact (Finset.mem_sdiff.mp ((hU j hj).1 hvU)).2 hvP
    simp only [a, dite_eq_right hNo]
  · intro j hj L hL hHalf
    have hBig := (hU j hj).2
    have hSum : (S j).card < (U j).card + L.card := by
      have := hk j hj
      omega
    refine clause_product_eq_zero (S j) (U j) L _ ?_ hL hSum ?_
    · exact ((hU j hj).1.trans Finset.sdiff_subset)
    · intro v hv
      rw [ha j hj v hv]
      cases target j <;> simp

#print axioms exists_private_majority
#print axioms exists_disjoint_majorities
#print axioms fixed_assignment_kills_majority_clauses

#print axioms exists_private_gt
#print axioms exists_disjoint_cores
#print axioms clause_product_eq_zero

end MajPCPeel
