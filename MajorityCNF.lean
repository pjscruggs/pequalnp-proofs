import Mathlib

open Finset

namespace MajorityCNF

def halfUp (n : ℕ) : ℕ := n / 2 + 1

def Sized (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard (halfUp n))

instance (n) : Fintype (Sized n) := by unfold Sized; infer_instance

def sz {n} (a : Sized n) : Finset (Fin n) := a.val

theorem sz_card {n} (a : Sized n) : (sz a).card = halfUp n :=
  (mem_powersetCard.mp a.property).2

theorem sized_card (n) : Fintype.card (Sized n) = Nat.choose n (halfUp n) := by
  unfold Sized
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

abbrev Index (k l : ℕ) := Σ a : Sized k, ↥(sz a) → Sized l

def rowEmb {k l : ℕ} (i : Fin k) : Fin l ↪ Fin k × Fin l :=
  ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩

def support {k l} (a : Index k l) : Finset (Fin k × Fin l) :=
  univ.biUnion fun i : ↥(sz a.1) => (sz (a.2 i)).map (rowEmb i.val)

theorem mem_support {k l} (a : Index k l) (i : Fin k) (j : Fin l) :
    (i, j) ∈ support a ↔ ∃ h : i ∈ sz a.1, j ∈ sz (a.2 ⟨i, h⟩) := by
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp h
    obtain ⟨v, hv, he⟩ := mem_map.mp hu
    have he1 : u.val = i := congrArg Prod.fst he
    have he2 : v = j := congrArg Prod.snd he
    subst i
    subst j
    exact ⟨u.property, hv⟩
  · rintro ⟨h, hj⟩
    exact mem_biUnion.mpr ⟨⟨i,h⟩, mem_univ _, mem_map.mpr ⟨j, hj, rfl⟩⟩

theorem support_injective (k l : ℕ) : Function.Injective (support (k := k) (l := l)) := by
  rintro ⟨a, f⟩ ⟨b, g⟩ he
  have outer {a b : Sized k} {f : ↥(sz a) → Sized l} {g : ↥(sz b) → Sized l}
      (hh : support (⟨a,f⟩ : Index k l) = support ⟨b,g⟩) : sz a ⊆ sz b := by
    intro i hi
    have hn : (sz (f ⟨i, hi⟩)).Nonempty := by
      apply card_pos.mp
      rw [sz_card]
      simp [halfUp]
    obtain ⟨j, hj⟩ := hn
    have hm := (mem_support (⟨a,f⟩ : Index k l) i j).mpr ⟨hi,hj⟩
    rw [hh] at hm
    exact ((mem_support (⟨b,g⟩ : Index k l) i j).mp hm).choose
  have hab : a = b := Subtype.ext (Subset.antisymm (outer he) (outer he.symm))
  subst b
  congr 1
  funext i
  apply Subtype.ext
  ext j
  have h₁ := mem_support (⟨a,f⟩ : Index k l) i.val j
  have h₂ := mem_support (⟨a,g⟩ : Index k l) i.val j
  rw [he] at h₁
  change (j ∈ sz (f i) ↔ j ∈ sz (g i))
  simpa using h₁.symm.trans h₂

noncomputable def clauses (k l : ℕ) : Finset (Finset (Fin k × Fin l)) := by
  classical
  exact univ.image support

theorem count (k l : ℕ) :
    (clauses k l).card = Nat.choose k (halfUp k) * Nat.choose l (halfUp l) ^ halfUp k := by
  classical
  unfold clauses
  rw [card_image_of_injective _ (support_injective k l), card_univ, Fintype.card_sigma]
  have hp (a : Sized k) : Fintype.card (↥(sz a) → Sized l) =
      Nat.choose l (halfUp l) ^ halfUp k := by
    rw [Fintype.card_pi, Finset.prod_const, card_univ, Fintype.card_coe, sz_card, sized_card]
  simp [hp, sized_card]

theorem support_width {k l} (a : Index k l) :
    (support a).card = halfUp k * halfUp l := by
  unfold support
  rw [card_biUnion]
  · simp [sz_card]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro v hi hj
    obtain ⟨x, _, hx⟩ := mem_map.mp hi
    obtain ⟨y, _, hy⟩ := mem_map.mp hj
    exact hij (Subtype.ext (congrArg Prod.fst (hx.trans hy.symm)))

theorem width {k l} {c : Finset (Fin k × Fin l)} (hc : c ∈ clauses k l) :
    c.card = halfUp k * halfUp l := by
  classical
  obtain ⟨a, _, rfl⟩ := mem_image.mp hc
  exact support_width a

def majority {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (halfUp n ≤ (univ.filter fun i => x i = true).card)

theorem majority_ne_iff {n : ℕ} (hn : n % 2 = 1) (x : Fin n → Bool) (t : Bool) :
    majority x ≠ t ↔ ∃ a : Sized n, ∀ i ∈ sz a, x i ≠ t := by
  let bad := (univ : Finset (Fin n)).filter fun i => x i ≠ t
  have hp : (∃ a : Sized n, ∀ i ∈ sz a, x i ≠ t) ↔ halfUp n ≤ bad.card := by
    constructor
    · rintro ⟨a, ha⟩
      rw [← sz_card a]
      exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ha i hi⟩
    · intro h
      obtain ⟨s, hs, hs'⟩ := exists_subset_card_eq h
      exact ⟨⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs'⟩⟩,
        fun i hi => (mem_filter.mp (hs hi)).2⟩
  rw [hp]
  have hCards := card_filter_add_card_filter_not (s := univ) (fun i : Fin n => x i = true)
  rw [card_univ, Fintype.card_fin] at hCards
  cases t
  · have hBad : bad = univ.filter (fun i => x i = true) := by ext i; simp [bad]
    simp [hBad, majority]
  · have hArith : (¬ halfUp n ≤ (univ.filter fun i => x i = true).card) ↔
        halfUp n ≤ (univ.filter fun i => x i ≠ true).card := by
      have arith (a b : ℕ) (hab : a + b = n) :
          (¬ n / 2 + 1 ≤ a) ↔ n / 2 + 1 ≤ b := by omega
      exact arith _ _ hCards
    exact (show majority x ≠ true ↔ ¬ halfUp n ≤
      (univ.filter fun i => x i = true).card by simp [majority]).trans hArith

def satisfies {k l : ℕ} (x : Fin k × Fin l → Bool) (t : Bool) : Prop :=
  ∀ c ∈ clauses k l, ∃ v ∈ c, x v = t

theorem equivalent {k l : ℕ} (hk : k % 2 = 1) (hl : l % 2 = 1)
    (x : Fin k × Fin l → Bool) (t : Bool) :
    satisfies x t ↔ majority (fun i => majority fun j => x (i,j)) = t := by
  classical
  have hBad : majority (fun i => majority fun j => x (i,j)) ≠ t ↔ ¬ satisfies x t := by
    rw [majority_ne_iff hk]
    constructor
    · rintro ⟨a, ha⟩
      have hInner (i : ↥(sz a)) : ∃ b : Sized l, ∀ j ∈ sz b, x (i.val,j) ≠ t :=
        (majority_ne_iff hl _ _).mp (ha i.val i.property)
      choose f hf using hInner
      intro hs
      have hc : support (⟨a,f⟩ : Index k l) ∈ clauses k l :=
        mem_image.mpr ⟨⟨a,f⟩, mem_univ _, rfl⟩
      obtain ⟨⟨i,j⟩, hv, hval⟩ := hs _ hc
      obtain ⟨hi,hj⟩ := (mem_support ⟨a,f⟩ i j).mp hv
      exact hf ⟨i,hi⟩ j hj hval
    · intro hs
      unfold satisfies at hs
      push Not at hs
      obtain ⟨c, hc, hval⟩ := hs
      obtain ⟨⟨a,f⟩, _, rfl⟩ := mem_image.mp hc
      exact ⟨a, fun i hi => (majority_ne_iff hl _ _).mpr
        ⟨f ⟨i,hi⟩, fun j hj => hval (i,j) ((mem_support ⟨a,f⟩ i j).mpr ⟨hi,hj⟩)⟩⟩
  tauto

-- Rename the grid variables into any given ambient set of original inputs.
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
      ∀ v ∈ c, v ∈ Set.range e) := by
  refine ⟨?_, by rw [onInputs, card_map, count], ?_⟩
  · rw [← equivalent hk hl (fun v => x (e v)) t]
    constructor
    · intro hx c hc
      have hMap : c.map e ∈ onInputs e := mem_map.mpr ⟨c, hc, rfl⟩
      obtain ⟨v, hv, ht⟩ := hx _ hMap
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      exact ⟨u, hu, ht⟩
    · intro hx c hc
      obtain ⟨d, hd, rfl⟩ := mem_map.mp hc
      obtain ⟨u, hu, ht⟩ := hx _ hd
      exact ⟨e u, mem_map.mpr ⟨u, hu, rfl⟩, ht⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := mem_map.mp hc
    refine ⟨by change (d.map e).card = _; rw [card_map, width hd], ?_⟩
    intro v hv
    obtain ⟨u, _, h⟩ := mem_map.mp hv
    exact ⟨u, h⟩

#print axioms onInputs_exact
#print axioms count
#print axioms width
#print axioms equivalent

end MajorityCNF
