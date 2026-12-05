import Mathlib

/-!
Foundational formalization for Atserias, Dawar, and Verbitsky,
“On the dynamic width of the 3-colorability problem.”

The development below formalizes the homomorphism-to-K₃ view and a finite
partial-coloring extension strategy.  It proves the exact full-width boundary:
an extension strategy at width |V| exists exactly when the graph is 3-colorable.
This is the finite CSP consistency-game foundation, not the paper's difficult
width bounds or its random-graph constructions.
-/

namespace DynamicWidth

structure Graph (V : Type) where
  Adj : V → V → Prop
  adj_symm : ∀ ⦃u v⦄, Adj u v → Adj v u
  adj_irrefl : ∀ v, ¬ Adj v v

def ProperColoring {V : Type} (G : Graph V) (c : V → Fin 3) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

def ThreeColorable {V : Type} (G : Graph V) : Prop :=
  ∃ c : V → Fin 3, ProperColoring G c

def GraphHom {V W : Type} (G : Graph V) (H : Graph W) (f : V → W) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (f u) (f v)

def K3 : Graph (Fin 3) where
  Adj := fun a b => a ≠ b
  adj_symm := by
    intro a b hab
    exact hab.symm
  adj_irrefl := by
    intro a h
    exact h rfl

theorem threeColorable_iff_homToK3 {V : Type} (G : Graph V) :
    ThreeColorable G ↔ ∃ f : V → Fin 3, GraphHom G K3 f := by
  rfl

def MapsToTriangle {V : Type} (G : Graph V) (f : V → Fin 3) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v

theorem threeColorable_iff_mapsToTriangle {V : Type} (G : Graph V) :
    ThreeColorable G ↔ ∃ f : V → Fin 3, MapsToTriangle G f := by
  rfl

theorem properColoring_mapsToTriangle {V : Type} (G : Graph V)
    (c : V → Fin 3) : ProperColoring G c ↔ MapsToTriangle G c := by
  rfl

abbrev PartialColoring (V : Type) := V → Option (Fin 3)

def domain {V : Type} [Fintype V] [DecidableEq V]
    (p : PartialColoring V) : Finset V :=
  Finset.univ.filter fun v => (p v).isSome

def restrictTo {V : Type} [DecidableEq V]
    (p : PartialColoring V) (s : Finset V) : PartialColoring V :=
  fun v => if v ∈ s then p v else none

private theorem domain_restrict_subset {V : Type} [Fintype V]
    [DecidableEq V] (p : PartialColoring V) (s : Finset V) :
    domain (restrictTo p s) ⊆ domain p := by
  intro v hv
  have hsome : (restrictTo p s v).isSome := (Finset.mem_filter.mp hv).2
  have hsomep : (p v).isSome := by
    by_cases hs : v ∈ s
    · simpa [restrictTo, hs] using hsome
    · simp [restrictTo, hs] at hsome
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsomep⟩

def PartialProper {V : Type} (G : Graph V) (p : PartialColoring V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∀ a b, p u = some a → p v = some b → a ≠ b

def ExtendsAt {V : Type} (p q : PartialColoring V) (v : V) : Prop :=
  q v ≠ none ∧ ∀ w, w ≠ v → q w = p w

/-- A width-k extension strategy is a nonempty family of partial proper
colorings, each using at most k vertices, that can extend any member by any
new vertex while it has fewer than k pebbles. This is the existential
extension-strategy form of k-consistency for graph 3-coloring. -/
structure KStrategy {V : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) (k : Nat) where
  states : Set (PartialColoring V)
  states_finite : states.Finite
  empty_mem : (fun _ => none) ∈ states
  restrict_mem : ∀ p ∈ states, ∀ s : Finset V, restrictTo p s ∈ states
  proper : ∀ p ∈ states, PartialProper G p
  bounded : ∀ p ∈ states, (domain p).card ≤ k
  extend : ∀ p ∈ states, (domain p).card < k →
    ∀ v, p v = none → ∃ q ∈ states, ExtendsAt p q v

private theorem domain_insert_of_extendsAt {V : Type} [Fintype V]
    [DecidableEq V] (p q : PartialColoring V) (v : V)
    (he : ExtendsAt p q v) :
    domain q = insert v (domain p) := by
  apply Finset.ext
  intro w
  by_cases hw : w = v
  · subst w
    have hsome : (q v).isSome := Option.isSome_iff_ne_none.mpr he.1
    simp [domain, hsome]
  · have hqw : q w = p w := he.2 w hw
    simp [domain, hw, hqw]

private theorem domain_subset_univ {V : Type} [Fintype V]
    [DecidableEq V] (p : PartialColoring V) : domain p ⊆ Finset.univ := by
  intro v hv
  simp

private theorem coloring_of_total_partial {V : Type}
    (G : Graph V) (p : PartialColoring V)
    (hfull : ∀ v, p v ≠ none) (hproper : PartialProper G p) :
    ProperColoring G (fun v => (p v).getD 0) := by
  intro u v huv heq
  have hu := hfull u
  have hv := hfull v
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hu
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hv
  have hab : a ≠ b := hproper huv a b ha hb
  have hgetu : (p u).getD 0 = a := by simp [ha]
  have hgetv : (p v).getD 0 = b := by simp [hb]
  exact hab (hgetu.symm.trans (heq.trans hgetv))

/-- A strategy that survives at width `k` also survives at every smaller
width. The smaller strategy keeps just those states using at most `j` pebbles. -/
theorem KStrategy.lowerWidth {V : Type} [Fintype V] [DecidableEq V]
    {G : Graph V} {j k : Nat} (S : KStrategy G k) (hjk : j ≤ k) :
    Nonempty (KStrategy G j) := by
  classical
  let states : Set (PartialColoring V) :=
    {p | p ∈ S.states ∧ (domain p).card ≤ j}
  have hfinite : states.Finite := by
    apply S.states_finite.subset
    intro p hp
    exact hp.1
  refine ⟨⟨states, hfinite, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨S.empty_mem, by simp [domain]⟩
  · intro p hp s
    exact ⟨S.restrict_mem p hp.1 s,
      le_trans (Finset.card_le_card (domain_restrict_subset p s)) hp.2⟩
  · intro p hp
    exact S.proper p hp.1
  · intro p hp
    exact hp.2
  · intro p hp hlt v hpv
    obtain ⟨q, hqS, hqext⟩ := S.extend p hp.1 (lt_of_lt_of_le hlt hjk) v hpv
    have hdomq := domain_insert_of_extendsAt p q v hqext
    have hvnot : v ∉ domain p := by simp [domain, hpv]
    have hcardq : (domain q).card = (domain p).card + 1 := by
      rw [hdomq]
      simp [hvnot]
    have hqBound : (domain q).card ≤ j := by omega
    exact ⟨q, ⟨hqS, hqBound⟩, hqext⟩

/-- At full vertex width, an extension strategy exists iff there is a proper
3-coloring. The forward direction uses a maximum-size strategy state and one
more extension; the reverse direction takes all restrictions of a coloring. -/
theorem fullWidthStrategy_iff_threeColorable
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) :
    Nonempty (KStrategy G (Fintype.card V)) ↔ ThreeColorable G := by
  constructor
  · rintro ⟨S⟩
    classical
    let allStates : Finset (PartialColoring V) :=
      Finset.univ.filter fun p => p ∈ S.states
    have hstates : allStates.Nonempty := by
      refine ⟨(fun _ => none), ?_⟩
      simp [allStates, S.empty_mem]
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image allStates
      (fun q => (domain q).card) hstates
    have hpS : p ∈ S.states := (Finset.mem_filter.mp hp).2
    have hpbound := S.bounded p hpS
    have hdomSub : domain p ⊆ Finset.univ := domain_subset_univ p
    have hdomEq : domain p = Finset.univ := by
      by_contra hne
      have hproperSub : domain p ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨hdomSub, hne⟩
      have hlt : (domain p).card < Fintype.card V := by
        simpa using Finset.card_lt_card hproperSub
      have hltk : (domain p).card < Fintype.card V := hlt
      obtain ⟨v, hv⟩ := Finset.exists_of_ssubset hproperSub
      have hpv : p v = none := by
        by_contra hnot
        have : v ∈ domain p := by
          simp [domain, Option.isSome_iff_ne_none.mpr hnot]
        exact hv.2 this
      obtain ⟨q, hqS, hqext⟩ := S.extend p hpS hltk v hpv
      have hdomq := domain_insert_of_extendsAt p q v hqext
      have hvnot : v ∉ domain p := by simp [domain, hpv]
      have hcardq : (domain q).card = (domain p).card + 1 := by
        rw [hdomq]
        simp [hvnot]
      have hqmax : (domain q).card ≤ (domain p).card := hmax q (by
        simp [allStates, hqS])
      omega
    have htotal : ∀ v, p v ≠ none := by
      intro v hv
      have hmem : v ∈ domain p := by rw [hdomEq]; simp
      simp [domain, hv] at hmem
    exact ⟨fun v => (p v).getD 0, coloring_of_total_partial G p htotal
      (S.proper p hpS)⟩
  · rintro ⟨c, hc⟩
    classical
    let states : Set (PartialColoring V) :=
      {p | ∃ s : Finset V, p = fun v => if v ∈ s then some (c v) else none}
    have hfinite : states.Finite := by
      apply Set.Finite.subset (Set.toFinite (Set.univ : Set (PartialColoring V)))
      intro p hp
      simp
    refine ⟨⟨states, hfinite, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact ⟨∅, by funext v; simp⟩
    · intro p hp s
      obtain ⟨t, rfl⟩ := hp
      refine ⟨s ∩ t, ?_⟩
      funext v
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;>
        simp [restrictTo, Finset.mem_inter, hs, ht]
    · intro p hp
      obtain ⟨s, rfl⟩ := hp
      intro u v huv a b ha hb
      rcases (by simpa using ha) with ⟨hus, hca⟩
      rcases (by simpa using hb) with ⟨hvs, hcb⟩
      intro hab
      exact (hc huv) (hca.trans (hab.trans hcb.symm))
    · intro p hp
      obtain ⟨s, rfl⟩ := hp
      have hdom : domain (fun v => if v ∈ s then some (c v) else none) = s := by
        ext v
        simp [domain]
      rw [hdom]
      exact Finset.card_le_card (by intro v hv; simp)
    · intro p hp hlt v hpv
      obtain ⟨s, rfl⟩ := hp
      have hvnot : v ∉ s := by simpa using hpv
      refine ⟨(fun w => if w ∈ insert v s then some (c w) else none), ?_, ?_⟩
      · exact ⟨insert v s, rfl⟩
      · constructor
        · simp
        · intro w hw
          by_cases hws : w ∈ s
          · simp [hws]
          · have hwv : w ≠ v := by
              intro heq
              subst w
              exact hw rfl
            simp [Finset.mem_insert, hwv, hws]

/-- A non-3-colorable finite graph has no surviving strategy at full vertex
width. This is the existence witness needed to define its refutation width. -/
theorem no_fullWidthStrategy_of_not_threeColorable
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) :
    ¬ Nonempty (KStrategy G (Fintype.card V)) := by
  intro h
  exact hnc ((fullWidthStrategy_iff_threeColorable G).mp h)

def RefutedAtWidth {V : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) (k : Nat) : Prop :=
  ¬ Nonempty (KStrategy G k)

/-- The least width at which the finite partial-coloring consistency strategy
fails to exist, for a non-3-colorable graph. This is the strategy-side width
parameter; identifying it with every presentation of the paper's `W(G)` still
requires formalizing the paper's consistency/game equivalence. -/
noncomputable def consistencyWidth
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) : Nat := by
  classical
  exact Nat.find (p := RefutedAtWidth G) ⟨Fintype.card V,
    no_fullWidthStrategy_of_not_threeColorable G hnc⟩

theorem consistencyWidth_refutes
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) :
    ¬ Nonempty (KStrategy G (consistencyWidth G hnc)) := by
  classical
  exact Nat.find_spec (p := RefutedAtWidth G) ⟨Fintype.card V,
    no_fullWidthStrategy_of_not_threeColorable G hnc⟩

theorem consistencyWidth_le_card
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) :
    consistencyWidth G hnc ≤ Fintype.card V := by
  classical
  exact Nat.find_min' (p := RefutedAtWidth G) ⟨Fintype.card V,
    no_fullWidthStrategy_of_not_threeColorable G hnc⟩
    (m := Fintype.card V) (no_fullWidthStrategy_of_not_threeColorable G hnc)

/-- Refutation is monotone in width, and `consistencyWidth` is its least
refuting width. -/
theorem refutes_iff_consistencyWidth_le
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) (k : Nat) :
    (¬ Nonempty (KStrategy G k)) ↔ consistencyWidth G hnc ≤ k := by
  constructor
  · intro h
    classical
    exact Nat.find_min' (p := RefutedAtWidth G) ⟨Fintype.card V,
      no_fullWidthStrategy_of_not_threeColorable G hnc⟩ (m := k) h
  · intro hle hstrategy
    rcases hstrategy with ⟨S⟩
    exact (consistencyWidth_refutes G hnc) (KStrategy.lowerWidth S hle)

end DynamicWidth
