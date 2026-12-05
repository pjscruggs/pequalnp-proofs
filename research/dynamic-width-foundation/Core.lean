import Mathlib

/-!
Foundational formalization for Atserias, Dawar, and Verbitsky,
“On the dynamic width of the 3-colorability problem.”

The development below formalizes the homomorphism-to-K₃ view and a finite
partial-coloring extension strategy. It proves the exact full-width boundary
and strategy-side versions of both independence-number upper bounds in
Theorem 5.2. It does not formalize the paper's parameter equivalences,
lower-bound constructions, girth argument, or planar results.
-/

namespace DynamicWidth

structure Graph (V : Type) where
  Adj : V → V → Prop
  adj_symm : ∀ ⦃u v⦄, Adj u v → Adj v u
  adj_irrefl : ∀ v, ¬ Adj v v

/-- The graph induced on a finite vertex set, represented on the original
vertex type with vertices outside the set isolated. -/
def inducedSubgraph {V : Type} (G : Graph V) (s : Finset V) : Graph V where
  Adj u v := u ∈ s ∧ v ∈ s ∧ G.Adj u v
  adj_symm := by
    intro u v h
    exact ⟨h.2.1, h.1, G.adj_symm h.2.2⟩
  adj_irrefl := by
    intro v h
    exact G.adj_irrefl v h.2.2

theorem inducedSubgraph_edges_subset {V : Type} (G : Graph V)
    (s : Finset V) {u v : V} :
    (inducedSubgraph G s).Adj u v → G.Adj u v := fun h => h.2.2

theorem inducedSubgraph_univ_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) :
    inducedSubgraph G Finset.univ = G := by
  cases G
  simp [inducedSubgraph]

def ProperColoring {V : Type} (G : Graph V) (c : V → Fin 3) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

def ProperFourColoring {V : Type} (G : Graph V) (c : V → Fin 4) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

def IndependentSet {V : Type} (G : Graph V) (s : Finset V) : Prop :=
  ∀ ⦃u v⦄, u ∈ s → v ∈ s → ¬ G.Adj u v

def ProperOn {V : Type} (G : Graph V) (s : Finset V) (c : V → Fin 3) : Prop :=
  ∀ ⦃u v⦄, u ∈ s → v ∈ s → G.Adj u v → c u ≠ c v

def CanExtendColoringAt {V : Type} (G : Graph V) (s : Finset V)
    (c : V → Fin 3) (u : V) : Prop :=
  ∃ a, ∀ v, v ∈ s → G.Adj u v → a ≠ c v

def ThreeColorable {V : Type} (G : Graph V) : Prop :=
  ∃ c : V → Fin 3, ProperColoring G c

/-- Every non-3-colorable finite graph has an induced subgraph that is
non-3-colorable while deleting any one of its vertices makes it 3-colorable.
This is the minimal obstruction used in the paper's `3 α(G)+1` argument. -/
theorem exists_vertex_minimal_nonThreeColorable_induced
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) :
    ∃ s : Finset V,
      ¬ ThreeColorable (inducedSubgraph G s) ∧
      ∀ v ∈ s, ThreeColorable (inducedSubgraph G (s.erase v)) := by
  classical
  let bad : Finset (Finset V) :=
    Finset.univ.filter fun s => ¬ ThreeColorable (inducedSubgraph G s)
  have hbad : bad.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inducedSubgraph_univ_eq]
    exact hnc
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image bad Finset.card hbad
  refine ⟨s, (Finset.mem_filter.mp hs).2, ?_⟩
  intro v hv
  by_contra hnot
  have herase : s.erase v ∈ bad := by
    simp [bad, hnot]
  have hle := hmin (s.erase v) herase
  have hlt : (s.erase v).card < s.card := Finset.card_erase_lt_of_mem hv
  omega

theorem vertex_minimal_nonThreeColorable_is_fourColorable
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (s : Finset V) (hnc : ¬ ThreeColorable (inducedSubgraph G s))
    (hminimal : ∀ v ∈ s,
      ThreeColorable (inducedSubgraph G (s.erase v))) :
    ∃ c : V → Fin 4, ProperFourColoring (inducedSubgraph G s) c := by
  classical
  have hspos : 0 < s.card := by
    by_contra h
    have hs0 : s.card = 0 := by omega
    have hsempty : s = ∅ := Finset.card_eq_zero.mp hs0
    apply hnc
    refine ⟨fun _ => 0, ?_⟩
    intro u v huv
    simp [inducedSubgraph, hsempty] at huv
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hspos
  obtain ⟨c₃, hc₃⟩ := hminimal x hx
  let c : V → Fin 4 := fun v =>
    if v ∈ s.erase x then Fin.castSucc (c₃ v) else Fin.last 3
  have hcast (a : Fin 3) : Fin.castSucc a ≠ Fin.last 3 := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
    omega
  refine ⟨c, ?_⟩
  intro u v huv
  have huS := huv.1
  have hvS := huv.2.1
  by_cases hu : u = x
  · subst u
    by_cases hv : v = x
    · subst v
      exact False.elim ((inducedSubgraph G s).adj_irrefl x huv)
    · have hvErase : v ∈ s.erase x := Finset.mem_erase.mpr ⟨hv, hvS⟩
      simpa [c, Finset.mem_erase, hv, hvS] using (hcast (c₃ v)).symm
  · by_cases hv : v = x
    · subst v
      have huErase : u ∈ s.erase x := Finset.mem_erase.mpr ⟨hu, huS⟩
      simpa [c, Finset.mem_erase, hu, huS] using hcast (c₃ u)
    · have huErase : u ∈ s.erase x := Finset.mem_erase.mpr ⟨hu, huS⟩
      have hvErase : v ∈ s.erase x := Finset.mem_erase.mpr ⟨hv, hvS⟩
      have hdel : (inducedSubgraph G (s.erase x)).Adj u v :=
        ⟨huErase, hvErase, huv.2.2⟩
      simpa [c, Finset.mem_erase, hu, hv, huS, hvS] using hc₃ hdel

private theorem exists_blocked_color_extension {V : Type} [Fintype V]
    [DecidableEq V] (G : Graph V) (I : Finset V)
    (hI : IndependentSet G I) (c : V → Fin 3)
    (hc : ProperOn G (Finset.univ \ I) c)
    (hnc : ¬ ThreeColorable G) :
    ∃ u ∈ I, ¬ CanExtendColoringAt G (Finset.univ \ I) c u := by
  classical
  by_contra h
  push Not at h
  let S := Finset.univ \ I
  have hcan : ∀ u ∈ I, CanExtendColoringAt G S c u := by
    intro u hu
    simpa [S] using h u hu
  let d : V → Fin 3 := fun v =>
    if hv : v ∈ I then Classical.choose (hcan v hv) else c v
  have hd : ProperColoring G d := by
    intro u v huv
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
    · exact False.elim (hI hu hv huv)
    · have hvS : v ∈ S := by
        change v ∈ Finset.univ \ I
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      have hdiff := (Classical.choose_spec (hcan u hu)) v hvS huv
      simpa [d, hu, hv] using hdiff
    · have huS : u ∈ S := by
        change u ∈ Finset.univ \ I
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      have hdiff := (Classical.choose_spec (hcan v hv)) u huS
        (G.adj_symm huv)
      simpa [d, hu, hv] using hdiff.symm
    · have huS : u ∈ S := by
        change u ∈ Finset.univ \ I
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      have hvS : v ∈ S := by
        change v ∈ Finset.univ \ I
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      simpa [d, hu, hv] using hc huS hvS huv
  exact hnc ⟨d, hd⟩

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

/-- The loopless complete graph on `n` vertices. -/
def CompleteGraph (n : Nat) : Graph (Fin n) where
  Adj := fun u v => u ≠ v
  adj_symm := by
    intro u v huv
    exact huv.symm
  adj_irrefl := by
    intro v hv
    exact hv rfl

theorem completeGraph_four_notThreeColorable :
    ¬ ThreeColorable (CompleteGraph 4) := by
  rintro ⟨c, hc⟩
  have hinj : Function.Injective c := by
    intro u v huv
    by_contra hne
    exact (hc hne) huv
  have hcard := Fintype.card_le_of_injective c hinj
  norm_num at hcard

/-- Categorical graph product, used for the uniquely 3-colorable base graph
in the paper's linear lower-bound construction. -/
def categoricalProduct {V W : Type} (G : Graph V) (H : Graph W) :
    Graph (V × W) where
  Adj := fun x y => G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  adj_symm := by
    intro x y h
    exact ⟨G.adj_symm h.1, H.adj_symm h.2⟩
  adj_irrefl := by
    intro x h
    exact G.adj_irrefl x.1 h.1

theorem categoricalProduct_projRight_hom {V W : Type}
    (G : Graph V) (H : Graph W) :
    GraphHom (categoricalProduct G H) H Prod.snd := by
  intro x y h
  exact h.2

theorem categoricalProduct_with_K3_threeColorable {V : Type}
    (G : Graph V) : ThreeColorable (categoricalProduct G K3) := by
  refine ⟨fun x => x.2, ?_⟩
  intro x y h
  exact h.2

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

/-- Existential-positive graph formulas over a fixed set of variable names.
This syntax uses only equality, adjacency, conjunction, disjunction, and
existential quantification. -/
inductive EPFormula (ι : Type) where
  | truth
  | falsity
  | equal (x y : ι)
  | adjacent (x y : ι)
  | edgeConjunction (edges : Finset (ι × ι))
  | and (left right : EPFormula ι)
  | or (left right : EPFormula ι)
  | existsVar (x : ι) (body : EPFormula ι)
  | existsVars (body : EPFormula ι)

def EPFormula.Satisfies {ι V : Type} [DecidableEq ι] (G : Graph V) :
    EPFormula ι → (ι → V) → Prop
  | .truth, _ => True
  | .falsity, _ => False
  | .equal x y, env => env x = env y
  | .adjacent x y, env => G.Adj (env x) (env y)
  | .edgeConjunction edges, env =>
      ∀ p ∈ edges, G.Adj (env p.1) (env p.2)
  | .and left right, env => left.Satisfies G env ∧ right.Satisfies G env
  | .or left right, env => left.Satisfies G env ∨ right.Satisfies G env
  | .existsVar x body, env => ∃ v, body.Satisfies G (Function.update env x v)
  | .existsVars body, _ => ∃ env, body.Satisfies G env

theorem epFormula_satisfaction_preserved_by_homomorphism
    {ι V W : Type} [DecidableEq ι] (G : Graph V) (H : Graph W) (f : V → W)
    (hf : GraphHom G H f) (φ : EPFormula ι) (env : ι → V) :
    φ.Satisfies G env → φ.Satisfies H (fun x => f (env x)) := by
  induction φ generalizing env with
  | truth => simp [EPFormula.Satisfies]
  | falsity => simp [EPFormula.Satisfies]
  | equal x y => intro h; simpa [EPFormula.Satisfies] using congrArg f h
  | adjacent x y =>
      intro h
      exact hf h
  | edgeConjunction edges =>
      intro h p hp
      exact hf (h p hp)
  | and left right ihLeft ihRight =>
      rintro ⟨hl, hr⟩
      exact ⟨ihLeft env hl, ihRight env hr⟩
  | or left right ihLeft ihRight =>
      rintro (hl | hr)
      · exact Or.inl (ihLeft env hl)
      · exact Or.inr (ihRight env hr)
  | existsVar x body ih =>
      rintro ⟨v, hv⟩
      refine ⟨f v, ?_⟩
      have h := ih (Function.update env x v) hv
      have hEnv : (fun y => f (Function.update env x v y)) =
          Function.update (fun y => f (env y)) x (f v) := by
        funext y
        by_cases hy : y = x <;> simp [Function.update, hy]
      simpa [EPFormula.Satisfies, hEnv] using h
  | existsVars body ih =>
      rintro ⟨env, h⟩
      exact ⟨fun x => f (env x), ih env h⟩

/-- The canonical existential-positive sentence asserting that the source
graph has a homomorphism into the target. `existsVars` abbreviates a finite
block of existential quantifiers over the source vertices. -/
noncomputable def canonicalHomFormula {V : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) : EPFormula V := by
  classical
  exact .existsVars (.edgeConjunction
    (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2))

theorem canonicalHomFormula_satisfies_iff
    {V W : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) (H : Graph W) (env : V → W) :
    (canonicalHomFormula G).Satisfies H env ↔ ∃ f, GraphHom G H f := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro u v huv
    have hp : (u, v) ∈ Finset.univ.filter
        (fun p : V × V => G.Adj p.1 p.2) := by
      simp [huv]
    exact hf (u, v) hp
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro p hp
    exact hf (Finset.mem_filter.mp hp).2

theorem nonThreeColorable_iff_canonicalFormula_separates_from_K3
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) :
    ¬ ThreeColorable G ↔
      ∃ envG : V → V,
        (canonicalHomFormula G).Satisfies G envG ∧
        ∀ envK : V → Fin 3, ¬ (canonicalHomFormula G).Satisfies K3 envK := by
  constructor
  · intro hnc
    refine ⟨id, ?_, ?_⟩
    · apply (canonicalHomFormula_satisfies_iff G G id).2
      refine ⟨id, ?_⟩
      intro u v huv
      exact huv
    · intro envK hK
      obtain ⟨f, hf⟩ := (canonicalHomFormula_satisfies_iff G K3 envK).1 hK
      exact hnc ((threeColorable_iff_homToK3 G).2 ⟨f, hf⟩)
  · rintro ⟨envG, hG, hK⟩ hcolor
    obtain ⟨f, hf⟩ := (threeColorable_iff_homToK3 G).1 hcolor
    have hpres := epFormula_satisfaction_preserved_by_homomorphism
      G K3 f hf (canonicalHomFormula G) envG hG
    exact hK (fun v => f (envG v)) hpres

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

def PullbackCompatible {V W : Type} (f : W → V)
    (q : PartialColoring W) (p : PartialColoring V) : Prop :=
  ∀ x a, q x = some a → p (f x) = some a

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

def envSupport {V : Type} [Fintype V] [DecidableEq V] {k : Nat}
    (env : Fin k → V) : Finset V :=
  Finset.univ.image env

def envSupportExcept {V : Type} [Fintype V] [DecidableEq V] {k : Nat}
    (env : Fin k → V) (x : Fin k) : Finset V :=
  (Finset.univ.erase x).image env

theorem envSupport_update {V : Type} [Fintype V] [DecidableEq V] {k : Nat}
    (env : Fin k → V) (x : Fin k) (v : V) :
    envSupport (Function.update env x v) = insert v (envSupportExcept env x) := by
  classical
  ext w
  simp only [envSupport, envSupportExcept, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_erase]
  simp only [and_true]
  change (∃ y : Fin k, Function.update env x v y = w) ↔
    w = v ∨ ∃ y : Fin k, y ≠ x ∧ env y = w
  constructor
  · rintro ⟨y, hy⟩
    by_cases hyx : y = x
    · subst y
      simp [Function.update] at hy
      exact Or.inl hy.symm
    · right
      refine ⟨y, hyx, ?_⟩
      simpa [Function.update, hyx] using hy
  · rintro (h | ⟨y, hyx, hy⟩)
    · subst w
      exact ⟨x, by simp [Function.update]⟩
    · exact ⟨y, by simpa [Function.update, hyx] using hy⟩

private theorem domain_restrict_eq_of_subset {V : Type} [Fintype V]
    [DecidableEq V] (p : PartialColoring V) (s : Finset V)
    (hs : s ⊆ domain p) : domain (restrictTo p s) = s := by
  classical
  ext v
  simp only [domain, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v ∈ s
  · have hpv : (p v).isSome := (Finset.mem_filter.mp (hs hv)).2
    simp [restrictTo, hv, hpv]
  · simp [restrictTo, hv]

theorem KStrategy.state_after_env_update
    {V : Type} [Fintype V] [DecidableEq V] {k : Nat} {G : Graph V}
    (S : KStrategy G k) (p : PartialColoring V) (hp : p ∈ S.states)
    (env : Fin k → V) (hdom : domain p = envSupport env)
    (x : Fin k) (v : V) :
    ∃ q ∈ S.states, domain q = envSupport (Function.update env x v) ∧
      ∀ y, y ≠ x → q (env y) = p (env y) := by
  classical
  let keep := envSupportExcept env x
  have hkeep : keep ⊆ envSupport env := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
  have hkeepDomain : keep ⊆ domain p := by simpa [hdom] using hkeep
  let pKeep := restrictTo p keep
  have hpKeep : pKeep ∈ S.states := S.restrict_mem p hp keep
  have hdomKeep : domain pKeep = keep :=
    domain_restrict_eq_of_subset p keep hkeepDomain
  have hkeepCard : keep.card < k := by
    have hcard : keep.card ≤ (Finset.univ.erase x : Finset (Fin k)).card := by
      dsimp [keep, envSupportExcept]
      exact Finset.card_image_le
    have hxmem : x ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ x
    have herase : (Finset.univ.erase x : Finset (Fin k)).card = k - 1 := by
      rw [Finset.card_erase_of_mem hxmem]
      simp
    have hxlt : (x : Nat) < k := x.isLt
    have hpos : 0 < k := by omega
    rw [herase] at hcard
    exact lt_of_le_of_lt hcard (Nat.sub_lt hpos (by omega))
  have hsupport : envSupport (Function.update env x v) = insert v keep := by
    simpa [keep] using envSupport_update env x v
  by_cases hv : v ∈ keep
  · refine ⟨pKeep, hpKeep, ?_, ?_⟩
    · rw [hsupport, Finset.insert_eq_of_mem hv, hdomKeep]
    · intro y hy
      have hyKeep : env y ∈ keep := by
        exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, rfl⟩
      simp [pKeep, restrictTo, hyKeep]
  · have hpv : pKeep v = none := by simp [pKeep, restrictTo, hv]
    have hbound : (domain pKeep).card < k := by rw [hdomKeep]; exact hkeepCard
    obtain ⟨q, hq, he⟩ := S.extend pKeep hpKeep hbound v hpv
    have hdomq : domain q = insert v (domain pKeep) := by
      apply Finset.ext
      intro w
      by_cases hw : w = v
      · subst w
        have hsome : (q v).isSome := Option.isSome_iff_ne_none.mpr he.1
        simp [domain, hsome]
      · have hqw := he.2 w hw
        simp [domain, hw, hqw]
    refine ⟨q, hq, ?_, ?_⟩
    · rw [hsupport]
      simpa [hdomKeep] using hdomq
    · intro y hy
      have hyKeep : env y ∈ keep := by
        exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, rfl⟩
      have hyne : env y ≠ v := by
        intro heq
        subst v
        exact hv hyKeep
      rw [he.2 (env y) hyne]
      simp [pKeep, restrictTo, hyKeep]

def strategyColor {V : Type} (p : PartialColoring V) (v : V) : Fin 3 :=
  (p v).getD 0

private theorem partialColor_eq_some_strategyColor {V : Type}
    (p : PartialColoring V) (v : V) (hpv : p v ≠ none) :
    p v = some (strategyColor p v) := by
  cases h : p v with
  | none => exact (hpv h).elim
  | some a => simp [strategyColor, h]

private theorem not_none_of_mem_domain {V : Type} [Fintype V]
    [DecidableEq V] (p : PartialColoring V) (v : V)
    (hv : v ∈ domain p) : p v ≠ none := by
  intro h
  simp [domain, h] at hv

/-- A complete graph has a width-three extension strategy: every proper
partial coloring on at most three vertices can be extended at a fresh vertex
whenever fewer than three vertices are currently assigned. -/
theorem completeGraph_has_threeStrategy (n : Nat) :
    Nonempty (KStrategy (CompleteGraph n) 3) := by
  classical
  let states : Set (PartialColoring (Fin n)) :=
    {p | (domain p).card ≤ 3 ∧ PartialProper (CompleteGraph n) p}
  refine ⟨⟨states, Set.toFinite _, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change (domain (fun _ : Fin n => none)).card ≤ 3 ∧
      PartialProper (CompleteGraph n) (fun _ => none)
    simp [domain, PartialProper]
  · intro p hp s
    rcases hp with ⟨hbound, hproper⟩
    constructor
    · exact le_trans (Finset.card_le_card (domain_restrict_subset p s)) hbound
    · intro u v huv a b ha hb
      have hap : p u = some a := by
        by_cases hu : u ∈ s
        · simpa [restrictTo, hu] using ha
        · simp [restrictTo, hu] at ha
      have hbp : p v = some b := by
        by_cases hv : v ∈ s
        · simpa [restrictTo, hv] using hb
        · simp [restrictTo, hv] at hb
      exact hproper huv a b hap hbp
  · intro p hp u v huv a b ha hb
    exact hp.2 huv a b ha hb
  · intro p hp
    exact hp.1
  · intro p hp hlt v hv
    rcases hp with ⟨hbound, hproper⟩
    let used : Finset (Fin 3) := (domain p).image (strategyColor p)
    have hused : used.card ≤ (domain p).card := by
      exact Finset.card_image_le
    have hlt3 : used.card < (Finset.univ : Finset (Fin 3)).card := by
      simp only [Finset.card_fin]
      omega
    obtain ⟨a, haAll, haUnused⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hlt3
    have hnotUsed : a ∉ used := haUnused
    have hnew : (Function.update p v (some a) v) = some a := by
      simp
    have hdomain : domain (Function.update p v (some a)) = insert v (domain p) := by
      classical
      ext w
      by_cases hw : w = v
      · subst w
        simp [domain, hv]
      · simp [domain, hw]
    refine ⟨Function.update p v (some a), ?_, ?_⟩
    · change (domain (Function.update p v (some a))).card ≤ 3 ∧
        PartialProper (CompleteGraph n) (Function.update p v (some a))
      constructor
      · rw [hdomain]
        have hvdom : v ∉ domain p := by
          intro hvdom
          exact (not_none_of_mem_domain p v hvdom) hv
        rw [Finset.card_insert_of_notMem hvdom]
        omega
      · intro x y hxy b c hxb hyc
        have hxyne : x ≠ y := hxy
        by_cases hx : x = v
        · subst x
          have hy : y ≠ v := by
            intro heq
            exact hxyne heq.symm
          simp [Function.update, hy] at hyc
          have hmem : c ∈ used := by
            apply Finset.mem_image.mpr
            refine ⟨y, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
                (show (p y).isSome = true by rw [hyc]; rfl)⟩
            · have := partialColor_eq_some_strategyColor p y
                (by rw [hyc]; simp)
              exact Option.some.inj (this.symm.trans hyc)
          have hneq : a ≠ c := by
            intro heq
            exact hnotUsed (heq ▸ hmem)
          have hab : a = b := by
            exact Option.some.inj (by simpa [Function.update] using hxb)
          intro heq
          exact hneq (hab.trans heq)
        · by_cases hy : y = v
          · subst y
            have hxp : p x = some b := by simpa [Function.update, hx] using hxb
            have hmem : b ∈ used := by
              apply Finset.mem_image.mpr
              refine ⟨x, ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
                  (show (p x).isSome = true by rw [hxp]; rfl)⟩
              · have := partialColor_eq_some_strategyColor p x (by simp [hxp])
                exact Option.some.inj (this.symm.trans hxp)
            have hneq : b ≠ a := by
              intro heq
              exact hnotUsed (heq.symm ▸ hmem)
            have hac : a = c := by
              exact Option.some.inj (by simpa [Function.update] using hyc)
            intro heq
            exact hneq (heq.trans hac.symm)
          · have hxp : p x = some b := by simpa [Function.update, hx] using hxb
            have hyp : p y = some c := by simpa [Function.update, hy] using hyc
            exact hproper hxyne b c hxp hyp
    · constructor
      · simp [Function.update]
      · intro w hw
        simp [Function.update, hw]

/-- Removing edges cannot make a surviving partial-coloring strategy fail. -/
theorem KStrategy.weakenEdges {V : Type} [Fintype V] [DecidableEq V]
    {G H : Graph V} {k : Nat} (S : KStrategy G k)
    (hEdge : ∀ ⦃u v⦄, H.Adj u v → G.Adj u v) :
    Nonempty (KStrategy H k) := by
  refine ⟨⟨S.states, S.states_finite, S.empty_mem, S.restrict_mem, ?_,
    S.bounded, S.extend⟩⟩
  intro p hp u v huv a b ha hb
  exact S.proper p hp (hEdge huv) a b ha hb

/-- Duplicator can respond after Spoiler keeps any subcollection of the
currently pebbled vertices and asks to color a new vertex. -/
theorem KStrategy.respond_after_forgetting
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k : Nat}
    (S : KStrategy G k) (p : PartialColoring V) (hp : p ∈ S.states)
    (keep : Finset V) (hkeep : keep ⊆ domain p) (hsize : keep.card < k)
    (v : V) (hv : v ∉ keep) :
    ∃ q ∈ S.states, ExtendsAt (restrictTo p keep) q v := by
  have hdom := domain_restrict_eq_of_subset p keep hkeep
  have hpv : restrictTo p keep v = none := by simp [restrictTo, hv]
  exact S.extend (restrictTo p keep) (S.restrict_mem p hp keep)
    (by rw [hdom]; exact hsize) v hpv

/-- Finite-round Duplicator survival predicate for the `k`-width coloring
game. A Spoiler move may first retain any strict sub-`k` set of pebbles, then
request a new vertex. -/
def SurvivesColoringRounds {V : Type} [Fintype V] [DecidableEq V]
    {G : Graph V} {k : Nat} (S : KStrategy G k) :
    Nat → PartialColoring V → Prop
  | 0, p => p ∈ S.states
  | n + 1, p => p ∈ S.states ∧
      ∀ keep, keep ⊆ domain p → keep.card < k →
        ∀ v, v ∉ keep →
          ∃ q ∈ S.states,
            ExtendsAt (restrictTo p keep) q v ∧ SurvivesColoringRounds S n q

def LegalColorPosition {V : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) (k : Nat) (p : PartialColoring V) : Prop :=
  (domain p).card ≤ k ∧ PartialProper G p

/-- Survival for a specified number of rounds in the finite-width coloring
game, without assuming an already constructed invariant strategy family. -/
def RawColoringSurvival {V : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) (k : Nat) : Nat → PartialColoring V → Prop
  | 0, p => LegalColorPosition G k p
  | n + 1, p => LegalColorPosition G k p ∧
      ∀ keep, keep ⊆ domain p → keep.card < k →
        ∀ v, v ∉ keep →
          ∃ q, ExtendsAt (restrictTo p keep) q v ∧ RawColoringSurvival G k n q

private theorem rawColoringSurvival_drop_one
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k n : Nat}
    {p : PartialColoring V} :
    RawColoringSurvival G k (n + 1) p → RawColoringSurvival G k n p := by
  induction n generalizing p with
  | zero => intro h; exact h.1
  | succ n ih =>
      intro h
      refine ⟨h.1, ?_⟩
      intro keep hkeep hsize v hv
      obtain ⟨q, he, hq⟩ := h.2 keep hkeep hsize v hv
      exact ⟨q, he, ih hq⟩

theorem rawColoringSurvival_mono
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k m n : Nat}
    {p : PartialColoring V} (hmn : n ≤ m)
    (h : RawColoringSurvival G k m p) : RawColoringSurvival G k n p := by
  induction m generalizing n with
  | zero =>
      have : n = 0 := by omega
      subst n
      exact h
  | succ m ih =>
      cases n with
      | zero => exact h.1
      | succ n =>
          by_cases heq : n = m
          · subst n
            exact h
          · have hnm' : n + 1 ≤ m := by omega
            exact ih hnm' (rawColoringSurvival_drop_one h)

private theorem restrictTo_twice {V : Type} [DecidableEq V]
    (p : PartialColoring V) (s t : Finset V) (ht : t ⊆ s) :
    restrictTo (restrictTo p s) t = restrictTo p t := by
  funext v
  by_cases hv : v ∈ t
  · have hvs := ht hv
    simp [restrictTo, hv, hvs]
  · simp [restrictTo, hv]

private theorem domain_restrict_mem_subset {V : Type} [Fintype V]
    [DecidableEq V] (p : PartialColoring V) (s : Finset V)
    {v : V} (hv : v ∈ domain (restrictTo p s)) : v ∈ s := by
  by_contra hnot
  have hsome : (restrictTo p s v).isSome := (Finset.mem_filter.mp hv).2
  simp [restrictTo, hnot] at hsome

theorem rawColoringSurvival_restrict
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k n : Nat}
    (p : PartialColoring V) (s : Finset V)
    (h : RawColoringSurvival G k n p) :
    RawColoringSurvival G k n (restrictTo p s) := by
  induction n generalizing p s with
  | zero =>
      change LegalColorPosition G k (restrictTo p s)
      change LegalColorPosition G k p at h
      constructor
      · exact le_trans (Finset.card_le_card (domain_restrict_subset p s)) h.1
      · intro u v huv a b ha hb
        have hus : u ∈ s := by
          by_contra hn
          simp [restrictTo, hn] at ha
        have hvs : v ∈ s := by
          by_contra hn
          simp [restrictTo, hn] at hb
        have hpa : p u = some a := by simpa [restrictTo, hus] using ha
        have hpb : p v = some b := by simpa [restrictTo, hvs] using hb
        exact h.2 huv a b hpa hpb
  | succ n ih =>
      rcases h with ⟨hlegal, hnext⟩
      refine ⟨?_, ?_⟩
      · constructor
        · exact le_trans (Finset.card_le_card (domain_restrict_subset p s)) hlegal.1
        · intro u v huv a b ha hb
          have hus : u ∈ s := by
            by_contra hn
            simp [restrictTo, hn] at ha
          have hvs : v ∈ s := by
            by_contra hn
            simp [restrictTo, hn] at hb
          have hpa : p u = some a := by simpa [restrictTo, hus] using ha
          have hpb : p v = some b := by simpa [restrictTo, hvs] using hb
          exact hlegal.2 huv a b hpa hpb
      · intro keep hkeep hsize v hv
        have hkeepS : keep ⊆ s := by
          intro w hw
          exact domain_restrict_mem_subset p s (hkeep hw)
        have hkeepP : keep ⊆ domain p :=
          Finset.Subset.trans hkeep (domain_restrict_subset p s)
        obtain ⟨q, he, hq⟩ := hnext keep hkeepP hsize v hv
        refine ⟨q, ?_, hq⟩
        rw [restrictTo_twice p s keep hkeepS]
        exact he

theorem exists_response_surviving_all_rounds
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k : Nat}
    (p : PartialColoring V) (hparent :
      ∀ n, RawColoringSurvival G k (n + 1) p)
    (keep : Finset V) (hkeep : keep ⊆ domain p) (hsize : keep.card < k)
    (v : V) (hv : v ∉ keep) :
    ∃ q, ExtendsAt (restrictTo p keep) q v ∧
      ∀ n, RawColoringSurvival G k n q := by
  classical
  by_contra hnone
  push Not at hnone
  have hNoForever : ∀ q, ExtendsAt (restrictTo p keep) q v →
      ∃ n, ¬ RawColoringSurvival G k n q := by
    intro q hq
    by_contra hgood
    push Not at hgood
    obtain ⟨n, hfail⟩ := hnone q hq
    exact hfail (hgood n)
  let rank : PartialColoring V → Nat := fun q =>
    if hq : ExtendsAt (restrictTo p keep) q v then
      Nat.find (hNoForever q hq)
    else 0
  let bound : Nat := ∑ q : PartialColoring V, rank q
  obtain ⟨q, hq, hsurvive⟩ := hparent (bound + 1) |>.2
    keep hkeep hsize v hv
  have hrankEq : rank q = Nat.find (hNoForever q hq) := by
    simp [rank, hq]
  have hfail : ¬ RawColoringSurvival G k (rank q) q := by
    rw [hrankEq]
    exact Nat.find_spec (hNoForever q hq)
  have hrankle : rank q ≤ bound := by
    have hsum := Finset.single_le_sum
      (fun r _ => Nat.zero_le (rank r)) (Finset.mem_univ q)
    simpa [bound] using hsum
  have hreach : RawColoringSurvival G k (rank q) q :=
    rawColoringSurvival_mono (by omega) hsurvive
  exact hfail hreach

theorem exists_KStrategy_of_surviving_all_finite_rounds
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) (k : Nat)
    (hempty : ∀ n, RawColoringSurvival G k n (fun _ => none)) :
    Nonempty (KStrategy G k) := by
  classical
  let states : Set (PartialColoring V) :=
    {p | ∀ n, RawColoringSurvival G k n p}
  have hfinite : states.Finite := by
    apply Set.Finite.subset (Set.toFinite (Set.univ : Set (PartialColoring V)))
    intro p hp
    simp
  refine ⟨⟨states, hfinite, hempty, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp s n
    exact rawColoringSurvival_restrict p s (hp n)
  · intro p hp u v huv a b ha hb
    have hlegal := hp 0
    exact hlegal.2 huv a b ha hb
  · intro p hp
    exact (hp 0).1
  · intro p hp hlt v hpv
    have hnotmem : v ∉ domain p := by
      intro hmem
      have := not_none_of_mem_domain p v hmem
      exact this hpv
    obtain ⟨q, he, hq⟩ := exists_response_surviving_all_rounds p
      (fun n => hp (n + 1)) (domain p) (by intro w hw; exact hw) hlt v hnotmem
    have hrestrict : restrictTo p (domain p) = p := by
      funext w
      by_cases hw : w ∈ domain p
      · simp [restrictTo, hw]
      · have hnone : p w = none := by
          by_contra hne
          exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Option.isSome_iff_ne_none.mpr hne⟩)
        simp [restrictTo, hw, hnone]
    rw [hrestrict] at he
    exact ⟨q, hq, he⟩

theorem KStrategy.survives_all_finite_rounds
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k : Nat}
    (S : KStrategy G k) :
    ∀ n p, p ∈ S.states → RawColoringSurvival G k n p := by
  intro n
  induction n with
  | zero =>
      intro p hp
      exact ⟨S.bounded p hp, S.proper p hp⟩
  | succ n ih =>
      intro p hp
      refine ⟨⟨S.bounded p hp, S.proper p hp⟩, ?_⟩
      intro keep hkeep hsize v hv
      obtain ⟨q, hq, he⟩ := S.respond_after_forgetting
        p hp keep hkeep hsize v hv
      exact ⟨q, he, ih q hq⟩

theorem kStrategy_iff_surviving_all_finite_rounds
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) (k : Nat) :
    Nonempty (KStrategy G k) ↔
      ∀ n, RawColoringSurvival G k n (fun _ => none) := by
  constructor
  · rintro ⟨S⟩ n
    exact S.survives_all_finite_rounds n _ S.empty_mem
  · exact exists_KStrategy_of_surviving_all_finite_rounds G k

theorem no_kStrategy_iff_finite_coloring_game_loss
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V) (k : Nat) :
    ¬ Nonempty (KStrategy G k) ↔
      ∃ n, ¬ RawColoringSurvival G k n (fun _ => none) := by
  classical
  rw [kStrategy_iff_surviving_all_finite_rounds]
  simp only [not_forall]

theorem KStrategy.empty_survives_all_finite_rounds
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k : Nat}
    (S : KStrategy G k) :
    ∀ n, SurvivesColoringRounds S n (fun _ => none) := by
  have hall : ∀ n p, p ∈ S.states → SurvivesColoringRounds S n p := by
    intro n
    induction n with
    | zero => intro p hp; exact hp
    | succ n ih =>
        intro p hp
        refine ⟨hp, ?_⟩
        intro keep hkeep hsize v hv
        obtain ⟨q, hq, he⟩ := S.respond_after_forgetting
          p hp keep hkeep hsize v hv
        exact ⟨q, hq, he, ih q hq⟩
  intro n
  exact hall n _ S.empty_mem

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

/-- A surviving width-k strategy contains a state covering any prescribed
vertex set of size at most k. -/
theorem KStrategy.exists_state_with_domain {V : Type} [Fintype V]
    [DecidableEq V] {G : Graph V} {k : Nat} (S : KStrategy G k)
    (A : Finset V) (hA : A.card ≤ k) :
    ∃ p ∈ S.states, domain p = A := by
  classical
  revert hA
  induction A using Finset.induction_on with
  | empty =>
      intro hA
      refine ⟨fun _ => none, S.empty_mem, ?_⟩
      ext v
      simp [domain]
  | @insert a A hnot ih =>
      intro hA
      have hcard : (insert a A).card = A.card + 1 := by simp [hnot]
      have hAle : A.card ≤ k := by omega
      have hAlt : A.card < k := by omega
      obtain ⟨p, hp, hdom⟩ := ih hAle
      have hpv : p a = none := by
        by_contra hne
        have ha : a ∈ domain p := by
          simp [domain, Option.isSome_iff_ne_none.mpr hne]
        rw [hdom] at ha
        simp [hnot] at ha
      obtain ⟨q, hq, he⟩ := S.extend p hp (by simpa [hdom] using hAlt) a hpv
      have hdomq := domain_insert_of_extendsAt p q a he
      exact ⟨q, hq, by simp [hdomq, hdom]⟩

/-- Extension strategies pull back along graph homomorphisms. This is the
finite-width form of the Duplicator simulation used in the girth argument. -/
theorem KStrategy.pullbackAlongHom
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : Graph V} {H : Graph W} {k : Nat} (S : KStrategy G k)
    (f : W → V) (hf : GraphHom H G f) :
    Nonempty (KStrategy H k) := by
  classical
  let states : Set (PartialColoring W) :=
    {q | (domain q).card ≤ k ∧
      ∃ p ∈ S.states, PullbackCompatible f q p}
  have hfinite : states.Finite := by
    apply Set.Finite.subset (Set.toFinite (Set.univ : Set (PartialColoring W)))
    intro q hq
    simp
  refine ⟨⟨states, hfinite, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨by simp [domain], (fun _ => none), S.empty_mem, ?_⟩
    intro x a hx
    simp at hx
  · intro q hq s
    rcases hq with ⟨hbound, p, hp, hcompat⟩
    refine ⟨le_trans (Finset.card_le_card (domain_restrict_subset q s)) hbound,
      p, hp, ?_⟩
    intro x a hqx
    by_cases hs : x ∈ s
    · exact hcompat x a (by simpa [restrictTo, hs] using hqx)
    · simp [restrictTo, hs] at hqx
  · intro q hq x y hxy a b hqx hqy
    rcases hq with ⟨_, p, hp, hcompat⟩
    exact S.proper p hp (hf hxy) a b (hcompat x a hqx) (hcompat y b hqy)
  · exact fun q hq => hq.1
  · intro q hq hlt v hqv
    rcases hq with ⟨hbound, p, hp, hcompat⟩
    let keep := (domain q).image f
    have hkeep : keep ⊆ domain p := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hxne : q x ≠ none := by
        intro hnone
        simp [domain, hnone] at hx
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hxne
      have hpa := hcompat x a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr (by
        rw [hpa]
        simp)⟩
    let pKeep := restrictTo p keep
    have hpKeep : pKeep ∈ S.states := S.restrict_mem p hp keep
    have hdomKeep : domain pKeep = keep :=
      domain_restrict_eq_of_subset p keep hkeep
    have hcardKeep : keep.card < k := by
      have hcard : keep.card ≤ (domain q).card := Finset.card_image_le
      omega
    have hcompatKeep : ∀ x a, q x = some a → pKeep (f x) = some a := by
      intro x a hqa
      have hxmem : x ∈ domain q := by
        simp [domain, hqa]
      have hfxkeep : f x ∈ keep := Finset.mem_image.mpr ⟨x, hxmem, rfl⟩
      have hbase := hcompat x a hqa
      simpa [pKeep, restrictTo, hfxkeep] using hbase
    by_cases hvKeep : f v ∈ keep
    · have hpv : pKeep (f v) ≠ none := by
        intro hnone
        have hmem : f v ∈ domain pKeep := by rw [hdomKeep]; exact hvKeep
        simp [domain, hnone] at hmem
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hpv
      let q' : PartialColoring W := Function.update q v (some a)
      have he : ExtendsAt q q' v := by
        constructor
        · simp [q']
        · intro x hx
          simp [q', hx]
      have hbound' : (domain q').card ≤ k := by
        rw [domain_insert_of_extendsAt q q' v he]
        have hvnot : v ∉ domain q := by
          intro hmem
          exact (not_none_of_mem_domain q v hmem) hqv
        simp [hvnot]
        omega
      refine ⟨q', ⟨hbound', ⟨pKeep, hpKeep, ?_⟩⟩, he⟩
      intro x b hqb
      by_cases hx : x = v
      · subst x
        have hqv' : q' v = some b := hqb
        simp [q'] at hqv'
        simpa [hqv'] using ha
      · have hqxb : q x = some b := by simpa [q', Function.update, hx] using hqb
        exact hcompatKeep x b hqxb
    · have hpv : pKeep (f v) = none := by simp [pKeep, restrictTo, hvKeep]
      have hboundKeep : (domain pKeep).card < k := by
        rw [hdomKeep]
        exact hcardKeep
      obtain ⟨p', hp', he⟩ := S.extend pKeep hpKeep hboundKeep (f v) hpv
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 he.1
      let q' : PartialColoring W := Function.update q v (some a)
      have he' : ExtendsAt q q' v := by
        constructor
        · simp [q']
        · intro x hx
          simp [q', hx]
      have hbound' : (domain q').card ≤ k := by
        rw [domain_insert_of_extendsAt q q' v he']
        have hvnot : v ∉ domain q := by
          intro hmem
          exact (not_none_of_mem_domain q v hmem) hqv
        simp [hvnot]
        omega
      refine ⟨q', ⟨hbound', ⟨p', hp', ?_⟩⟩, he'⟩
      intro x b hqb
      by_cases hx : x = v
      · subst x
        have hqv' : q' v = some b := hqb
        simp [q'] at hqv'
        simpa [hqv'] using ha
      · have hqxb : q x = some b := by simpa [q', Function.update, hx] using hqb
        have hfxkeep : f x ∈ keep := by
          exact Finset.mem_image.mpr ⟨x, by simp [domain, hqxb], rfl⟩
        have hfxne : f x ≠ f v := by
          intro heq
          exact hvKeep (heq ▸ hfxkeep)
        have hbase := hcompatKeep x b hqxb
        rw [he.2 (f x) hfxne]
        exact hbase

/-- A width-`k` extension strategy preserves every existential-positive
formula using the `k` variable names from `Fin k`: a satisfying assignment in
the source can be answered in `K3`. -/
theorem KStrategy.preserves_kVariable_EPFormula
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k : Nat}
    (S : KStrategy G k) (φ : EPFormula (Fin k)) (env : Fin k → V)
    (p : PartialColoring V) (hp : p ∈ S.states)
    (hdom : domain p = envSupport env) :
    φ.Satisfies G env → φ.Satisfies K3 (fun x => strategyColor p (env x)) := by
  classical
  induction φ generalizing env p with
  | truth => simp [EPFormula.Satisfies]
  | falsity => simp [EPFormula.Satisfies]
  | equal x y =>
      intro heq
      change env x = env y at heq
      change strategyColor p (env x) = strategyColor p (env y)
      exact congrArg (strategyColor p) heq
  | adjacent x y =>
      intro hadj
      have hxmem : env x ∈ domain p := by
        rw [hdom]
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      have hymem : env y ∈ domain p := by
        rw [hdom]
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
      have hpx := partialColor_eq_some_strategyColor p (env x)
        (not_none_of_mem_domain p (env x) hxmem)
      have hpy := partialColor_eq_some_strategyColor p (env y)
        (not_none_of_mem_domain p (env y) hymem)
      have hcolors := S.proper p hp hadj (strategyColor p (env x))
        (strategyColor p (env y)) hpx hpy
      exact hcolors
  | edgeConjunction edges =>
      intro hedges pair hpair
      have hadj := hedges pair hpair
      have hxmem : env pair.1 ∈ domain p := by
        rw [hdom]
        exact Finset.mem_image.mpr ⟨pair.1, Finset.mem_univ _, rfl⟩
      have hymem : env pair.2 ∈ domain p := by
        rw [hdom]
        exact Finset.mem_image.mpr ⟨pair.2, Finset.mem_univ _, rfl⟩
      have hpx := partialColor_eq_some_strategyColor p (env pair.1)
        (not_none_of_mem_domain p _ hxmem)
      have hpy := partialColor_eq_some_strategyColor p (env pair.2)
        (not_none_of_mem_domain p _ hymem)
      exact S.proper p hp hadj _ _ hpx hpy
  | and left right ihLeft ihRight =>
      rintro ⟨hl, hr⟩
      exact ⟨ihLeft env p hp hdom hl, ihRight env p hp hdom hr⟩
  | or left right ihLeft ihRight =>
      rintro (hl | hr)
      · exact Or.inl (ihLeft env p hp hdom hl)
      · exact Or.inr (ihRight env p hp hdom hr)
  | existsVar x body ih =>
      rintro ⟨v, hv⟩
      obtain ⟨q, hq, hqdom, hkeep⟩ :=
        S.state_after_env_update p hp env hdom x v
      have hbody := ih (Function.update env x v) q hq hqdom hv
      have hEnv : (fun y => strategyColor q (Function.update env x v y)) =
          Function.update (fun y => strategyColor p (env y)) x
            (strategyColor q v) := by
        funext y
        by_cases hy : y = x
        · subst y
          simp [Function.update]
        · have hval := hkeep y hy
          simp [Function.update, hy, strategyColor, hval]
      refine ⟨strategyColor q v, ?_⟩
      change body.Satisfies K3
        (Function.update (fun y => strategyColor p (env y)) x (strategyColor q v))
      rw [← hEnv]
      exact hbody
  | existsVars body ih =>
      rintro ⟨env', hv⟩
      have hcard : (envSupport env').card ≤ k := by
        calc
          (envSupport env').card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_image_le
          _ = k := by simp
      obtain ⟨p', hp', hdom'⟩ := S.exists_state_with_domain
        (envSupport env') hcard
      have hbody := ih env' p' hp' hdom' hv
      exact ⟨fun x => strategyColor p' (env' x), hbody⟩

/-- If a width-`k` strategy survives, no existential-positive sentence with
these `k` variable names can distinguish the graph from `K3`. -/
theorem KStrategy.satisfying_assignment_transfers_to_K3
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {k : Nat}
    (S : KStrategy G k) (φ : EPFormula (Fin k))
    (hG : ∃ env : Fin k → V, φ.Satisfies G env) :
    ∃ env : Fin k → Fin 3, φ.Satisfies K3 env := by
  obtain ⟨env, hφ⟩ := hG
  have hcard : (envSupport env).card ≤ k := by
    calc
      (envSupport env).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_image_le
      _ = k := by simp
  obtain ⟨p, hp, hdom⟩ := S.exists_state_with_domain (envSupport env) hcard
  exact ⟨fun x => strategyColor p (env x),
    S.preserves_kVariable_EPFormula φ env p hp hdom hφ⟩

private theorem pullback_partialProper
    {V W : Type} {G : Graph V} {H : Graph W} {f : W → V}
    (hf : GraphHom H G f) (p : PartialColoring V) (q : PartialColoring W)
    (hp : PartialProper G p) (hcompat : PullbackCompatible f q p) :
    PartialProper H q := by
  intro u v huv a b ha hb
  exact hp (hf huv) a b (hcompat u a ha) (hcompat v b hb)

theorem rawColoringSurvival_pullbackAlongHom
    {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : Graph V} {H : Graph W} {k n : Nat}
    (f : W → V) (hf : GraphHom H G f)
    (p : PartialColoring V) (q : PartialColoring W)
    (hcompat : PullbackCompatible f q p)
    (hqbound : (domain q).card ≤ k)
    (hp : RawColoringSurvival G k n p) :
    RawColoringSurvival H k n q := by
  classical
  induction n generalizing p q with
  | zero =>
      change LegalColorPosition G k p at hp
      change LegalColorPosition H k q
      exact ⟨hqbound, pullback_partialProper hf p q hp.2 hcompat⟩
  | succ n ih =>
      rcases hp with ⟨hpLegal, hnext⟩
      refine ⟨⟨hqbound, pullback_partialProper hf p q hpLegal.2 hcompat⟩, ?_⟩
      intro keep hkeep hsize v hv
      let keepG := keep.image f
      have hkeepG : keepG ⊆ domain p := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hxDomain := hkeep hx
        have hxne : q x ≠ none := by
          intro hnone
          simp [domain, hnone] at hxDomain
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hxne
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [hcompat x a ha]; simp⟩
      have hdomQKeep : domain (restrictTo q keep) = keep :=
        domain_restrict_eq_of_subset q keep hkeep
      have hcompatKeep : PullbackCompatible f (restrictTo q keep)
          (restrictTo p keepG) := by
        intro x a hqx
        have hxKeep : x ∈ keep := by
          by_contra hnot
          simp [restrictTo, hnot] at hqx
        have hpa := hcompat x a (by simpa [restrictTo, hxKeep] using hqx)
        have hfxKeep : f x ∈ keepG := Finset.mem_image.mpr ⟨x, hxKeep, rfl⟩
        simpa [restrictTo, hxKeep, hfxKeep] using hpa
      have hkeepBound : keepG.card < k := by
        have hcard : keepG.card ≤ keep.card := Finset.card_image_le
        omega
      by_cases hvG : f v ∈ keepG
      · have hpKeepRaw : RawColoringSurvival G k n (restrictTo p keepG) :=
          rawColoringSurvival_restrict p keepG
            (rawColoringSurvival_mono (Nat.le_succ n) ⟨hpLegal, hnext⟩)
        have hpvkeep : (restrictTo p keepG) (f v) ≠ none := by
          intro hnone
          have hmem : f v ∈ domain (restrictTo p keepG) := by
            rw [domain_restrict_eq_of_subset p keepG hkeepG]
            exact hvG
          simp [domain, hnone] at hmem
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hpvkeep
        let q' := Function.update (restrictTo q keep) v (some a)
        have he : ExtendsAt (restrictTo q keep) q' v := by
          constructor
          · simp [q']
          · intro x hx
            simp [q', hx]
        have hbound' : (domain q').card ≤ k := by
          rw [domain_insert_of_extendsAt _ _ _ he]
          rw [hdomQKeep]
          simp [hv]
          omega
        have hcompat' : PullbackCompatible f q' (restrictTo p keepG) := by
          intro x b hqb
          by_cases hx : x = v
          · subst x
            have hqva : q' v = some b := hqb
            simp [q'] at hqva
            simpa [hqva] using ha
          · have hqx : (restrictTo q keep) x = some b := by
              simpa [q', hx] using hqb
            exact hcompatKeep x b hqx
        exact ⟨q', he, ih (restrictTo p keepG) q' hcompat' hbound' hpKeepRaw⟩
      · obtain ⟨p', heG, hp'⟩ := hnext keepG hkeepG hkeepBound (f v) hvG
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 heG.1
        let q' := Function.update (restrictTo q keep) v (some a)
        have he : ExtendsAt (restrictTo q keep) q' v := by
          constructor
          · simp [q']
          · intro x hx
            simp [q', hx]
        have hbound' : (domain q').card ≤ k := by
          rw [domain_insert_of_extendsAt _ _ _ he]
          rw [hdomQKeep]
          simp [hv]
          omega
        have hcompat' : PullbackCompatible f q' p' := by
          intro x b hqb
          by_cases hx : x = v
          · subst x
            have hqva : q' v = some b := hqb
            simp [q'] at hqva
            simpa [hqva] using ha
          · have hqx : (restrictTo q keep) x = some b := by
              simpa [q', hx] using hqb
            have hxKeep : x ∈ keep := by
              by_contra hnot
              simp [restrictTo, hnot] at hqx
            have hfxKeep : f x ∈ keepG := Finset.mem_image.mpr ⟨x, hxKeep, rfl⟩
            have hbase := hcompatKeep x b hqx
            have hfxNe : f x ≠ f v := by
              intro heq
              exact hvG (heq ▸ hfxKeep)
            rw [heG.2 (f x) hfxNe]
            exact hbase
        exact ⟨q', he, ih p' q' hcompat' hbound' hp'⟩

theorem rawColoringSurvival_weakenEdges
    {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {k n : Nat}
    {p : PartialColoring V}
    (hEdge : ∀ ⦃u v⦄, H.Adj u v → G.Adj u v)
    (h : RawColoringSurvival G k n p) : RawColoringSurvival H k n p := by
  induction n generalizing p with
  | zero =>
      change LegalColorPosition G k p at h
      change LegalColorPosition H k p
      exact ⟨h.1, fun u v huv a b ha hb => h.2 (hEdge huv) a b ha hb⟩
  | succ n ih =>
      rcases h with ⟨hlegal, hnext⟩
      refine ⟨⟨hlegal.1, ?_⟩, ?_⟩
      · intro u v huv a b ha hb
        exact hlegal.2 (hEdge huv) a b ha hb
      · intro keep hkeep hsize v hv
        obtain ⟨q, he, hq⟩ := hnext keep hkeep hsize v hv
        exact ⟨q, he, ih hq⟩

/-- Finite-round form of the paper's game monotonicity lemma: adding graph
edges can only help Spoiler; a homomorphism lets Duplicator pull back a
finite-horizon strategy. -/
theorem finite_coloring_game_monotone_for_subgraphs
    {V : Type} [Fintype V] [DecidableEq V] {G H : Graph V} {k n : Nat}
    (hEdge : ∀ ⦃u v⦄, H.Adj u v → G.Adj u v) :
    RawColoringSurvival G k n (fun _ => none) →
      RawColoringSurvival H k n (fun _ => none) :=
  rawColoringSurvival_weakenEdges hEdge

theorem finite_coloring_game_pullback_along_hom
    {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : Graph V} {H : Graph W}
    {k n : Nat} (f : W → V) (hf : GraphHom H G f) :
    RawColoringSurvival G k n (fun _ => none) →
      RawColoringSurvival H k n (fun _ => none) := by
  intro h
  exact rawColoringSurvival_pullbackAlongHom f hf
    (fun _ => none) (fun _ => none)
    (by intro x a hx; simp at hx)
    (by simp [domain]) h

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

/-- The first independent-set bound from the paper: fixing a coloring on the
complement of an independent set, one more pebble must expose an unextendable
vertex. -/
theorem no_strategy_at_independent_complement_width
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (I : Finset V) (hI : IndependentSet G I)
    (hnc : ¬ ThreeColorable G) :
    ¬ Nonempty (KStrategy G ((Finset.univ \ I).card + 1)) := by
  classical
  intro hstrategy
  rcases hstrategy with ⟨S⟩
  let C := Finset.univ \ I
  have hCbound : C.card ≤ (C.card + 1) := Nat.le_succ _
  obtain ⟨p, hp, hdom⟩ := KStrategy.exists_state_with_domain S C hCbound
  let c : V → Fin 3 := fun v => (p v).getD 0
  have hc : ProperOn G C c := by
    intro u v hu hv huv
    have hpu : p u ≠ none := by
      intro hnone
      have hmem : u ∈ domain p := by rw [hdom]; exact hu
      simp [domain, hnone] at hmem
    have hpv : p v ≠ none := by
      intro hnone
      have hmem : v ∈ domain p := by rw [hdom]; exact hv
      simp [domain, hnone] at hmem
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hpu
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hpv
    have hab := S.proper p hp huv a b ha hb
    have hca : c u = a := by simp [c, ha]
    have hcb : c v = b := by simp [c, hb]
    exact hca.symm ▸ (hcb.symm ▸ hab)
  obtain ⟨u, hu, hblocked⟩ := exists_blocked_color_extension G I hI c hc hnc
  have huC : u ∉ C := by simp [C, hu]
  have hpu : p u = none := by
    by_contra hne
    have humem : u ∈ domain p := by
      simp [domain, Option.isSome_iff_ne_none.mpr hne]
    rw [hdom] at humem
    exact huC humem
  have hlt : (domain p).card < C.card + 1 := by rw [hdom]; exact Nat.lt_succ_self _
  obtain ⟨q, hq, he⟩ := S.extend p hp hlt u hpu
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 he.1
  have hcan : CanExtendColoringAt G C c u := by
    refine ⟨b, ?_⟩
    intro v hv huv
    have hvne : v ≠ u := by
      intro heq
      subst v
      exact huC hv
    have hqv := he.2 v hvne
    have hpv : p v ≠ none := by
      intro hnone
      have hvdom : v ∈ domain p := by rw [hdom]; exact hv
      simp [domain, hnone] at hvdom
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hpv
    have hqva : q v = some a := by rw [hqv]; exact ha
    have hba := S.proper q hq huv b a hb hqva
    have hcva : c v = a := by simp [c, ha]
    simpa [hcva] using hba
  exact hblocked hcan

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

theorem consistencyWidth_le_iff_finite_coloring_game_loss
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) (k : Nat) :
    consistencyWidth G hnc ≤ k ↔
      ∃ n, ¬ RawColoringSurvival G k n (fun _ => none) := by
  rw [← refutes_iff_consistencyWidth_le G hnc k]
  exact no_kStrategy_iff_finite_coloring_game_loss G k

theorem consistencyWidth_le_independent_complement
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) (I : Finset V)
    (hI : IndependentSet G I) :
    consistencyWidth G hnc ≤ (Finset.univ \ I).card + 1 := by
  apply (refutes_iff_consistencyWidth_le G hnc
    ((Finset.univ \ I).card + 1)).1
  exact no_strategy_at_independent_complement_width G I hI hnc

/-- A `k`-variable existential-positive separator is a certificate that the
strategy-side width is at most `k` (one direction of the paper's logic/width
characterization). -/
theorem consistencyWidth_le_of_kVariable_EP_separator
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) {k : Nat} (φ : EPFormula (Fin k))
    (hG : ∃ env : Fin k → V, φ.Satisfies G env)
    (hK : ∀ env : Fin k → Fin 3, ¬ φ.Satisfies K3 env) :
    consistencyWidth G hnc ≤ k := by
  apply (refutes_iff_consistencyWidth_le G hnc k).1
  intro hstrategy
  rcases hstrategy with ⟨S⟩
  obtain ⟨env, hφ⟩ := hG
  obtain ⟨envK, hφK⟩ := S.satisfying_assignment_transfers_to_K3 φ ⟨env, hφ⟩
  exact hK envK hφK

private theorem exists_max_independent_set {V : Type} [Fintype V]
    [DecidableEq V] (G : Graph V) :
    ∃ I : Finset V, IndependentSet G I ∧
      ∀ J, IndependentSet G J → J.card ≤ I.card := by
  classical
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter fun I => IndependentSet G I
  have hempty : IndependentSet G (∅ : Finset V) := by
    intro u v hu hv
    simp at hu
  have hne : indepSets.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [indepSets, hempty]
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image indepSets Finset.card hne
  refine ⟨I, (Finset.mem_filter.mp hI).2, ?_⟩
  intro J hJ
  exact hmax J (by simp [indepSets, hJ])

noncomputable def maxIndependentSet {V : Type} [Fintype V]
    [DecidableEq V] (G : Graph V) : Finset V :=
  Classical.choose (exists_max_independent_set G)

theorem maxIndependentSet_spec {V : Type} [Fintype V]
    [DecidableEq V] (G : Graph V) :
    IndependentSet G (maxIndependentSet G) ∧
      ∀ J, IndependentSet G J → J.card ≤ (maxIndependentSet G).card :=
  Classical.choose_spec (exists_max_independent_set G)

noncomputable def independenceNumber {V : Type} [Fintype V] [DecidableEq V]
    (G : Graph V) : Nat := (maxIndependentSet G).card

private theorem card_le_four_mul_independenceNumber_of_fourColoring
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (s : Finset V) (c : V → Fin 4)
    (hc : ProperFourColoring (inducedSubgraph G s) c) :
    s.card ≤ 4 * independenceNumber G := by
  classical
  let fiber : Fin 4 → Finset V := fun a => s.filter fun v => c v = a
  have hsum : s.card = ∑ a ∈ (Finset.univ : Finset (Fin 4)), (fiber a).card := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise
      (f := c) (s := s) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ => Finset.mem_univ _))
  have hbound : ∀ a, (fiber a).card ≤ independenceNumber G := by
    intro a
    apply (maxIndependentSet_spec G).2
    intro u v hu hv hadj
    have huEq : c u = a := (Finset.mem_filter.mp hu).2
    have hvEq : c v = a := (Finset.mem_filter.mp hv).2
    have hInduced : (inducedSubgraph G s).Adj u v :=
      ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hadj⟩
    exact (hc hInduced) (huEq.trans hvEq.symm)
  calc
    s.card = ∑ a ∈ (Finset.univ : Finset (Fin 4)), (fiber a).card := hsum
    _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin 4)), independenceNumber G := by
      apply Finset.sum_le_sum
      intro a ha
      exact hbound a
    _ = 4 * independenceNumber G := by simp

/-- The paper's `W(G) ≤ n - α(G) + 1` bound, formalized for the
strategy-side consistency width. -/
theorem consistencyWidth_le_n_minus_independenceNumber
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) :
    consistencyWidth G hnc ≤ Fintype.card V - independenceNumber G + 1 := by
  classical
  have hno := no_strategy_at_independent_complement_width G
    (maxIndependentSet G) (maxIndependentSet_spec G).1 hnc
  have hle := (refutes_iff_consistencyWidth_le G hnc
    ((Finset.univ \ maxIndependentSet G).card + 1)).1 hno
  have hcard : (Finset.univ \ maxIndependentSet G).card =
      Fintype.card V - (maxIndependentSet G).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  simpa [independenceNumber, hcard] using hle

/-- Strategy-side version of the paper's second upper bound in Theorem 5.2.
The induced-subgraph transfer and minimal-obstruction argument are explicit. -/
theorem consistencyWidth_le_three_mul_independenceNumber
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) :
    consistencyWidth G hnc ≤ 3 * independenceNumber G + 1 := by
  classical
  obtain ⟨s, hsBad, hsMinimal⟩ :=
    exists_vertex_minimal_nonThreeColorable_induced G hnc
  obtain ⟨c, hc⟩ := vertex_minimal_nonThreeColorable_is_fourColorable
    G s hsBad hsMinimal
  let fiber : Fin 4 → Finset V := fun a => s.filter fun v => c v = a
  have hsum : s.card = ∑ a ∈ (Finset.univ : Finset (Fin 4)), (fiber a).card := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise
      (f := c) (s := s) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ => Finset.mem_univ _))
  have hne : (Finset.univ : Finset (Fin 4)).Nonempty := by simp
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 4)) (fun a => (fiber a).card) hne
  let C := fiber a
  have hCs : C ⊆ s := by
    intro v hv
    exact (Finset.mem_filter.mp hv).1
  have hmaxBound : ∀ b, (fiber b).card ≤ C.card := by
    intro b
    exact hmax b (Finset.mem_univ b)
  have hsFour : s.card ≤ 4 * C.card := by
    calc
      s.card = ∑ b ∈ (Finset.univ : Finset (Fin 4)), (fiber b).card := hsum
      _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin 4)), C.card := by
        apply Finset.sum_le_sum
        intro b hb
        exact hmaxBound b
      _ = 4 * C.card := by simp
  have hCIndependent : IndependentSet G C := by
    intro u v hu hv hadj
    have huEq := (Finset.mem_filter.mp hu).2
    have hvEq := (Finset.mem_filter.mp hv).2
    have hAdj : (inducedSubgraph G s).Adj u v :=
      ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, hadj⟩
    exact (hc hAdj) (huEq.trans hvEq.symm)
  have hCAlpha : C.card ≤ independenceNumber G :=
    (maxIndependentSet_spec G).2 C hCIndependent
  let R := s \ C
  let I := Finset.univ \ R
  have hI : IndependentSet (inducedSubgraph G s) I := by
    intro u v hu hv hadj
    have huNotR : u ∉ R := (Finset.mem_sdiff.mp hu).2
    have hvNotR : v ∉ R := (Finset.mem_sdiff.mp hv).2
    have huC : u ∈ C := by
      by_contra hnot
      exact huNotR (Finset.mem_sdiff.mpr ⟨hadj.1, hnot⟩)
    have hvC : v ∈ C := by
      by_contra hnot
      exact hvNotR (Finset.mem_sdiff.mpr ⟨hadj.2.1, hnot⟩)
    have huEq := (Finset.mem_filter.mp huC).2
    have hvEq := (Finset.mem_filter.mp hvC).2
    exact (hc hadj) (huEq.trans hvEq.symm)
  have hComplement : (Finset.univ \ I) = R := by
    ext v
    simp [I]
  have hRcard : R.card = s.card - C.card := by
    simp only [R]
    rw [Finset.card_sdiff_of_subset hCs]
  have hHnc : ¬ ThreeColorable (inducedSubgraph G s) := hsBad
  have hTransfer : consistencyWidth G hnc ≤
      consistencyWidth (inducedSubgraph G s) hHnc := by
    apply (refutes_iff_consistencyWidth_le G hnc
      (consistencyWidth (inducedSubgraph G s) hHnc)).1
    intro hG
    rcases hG with ⟨SG⟩
    exact (consistencyWidth_refutes (inducedSubgraph G s) hHnc)
      (KStrategy.weakenEdges SG (by intro u v h; exact h.2.2))
  have hBoundH := consistencyWidth_le_independent_complement
    (inducedSubgraph G s) hHnc I hI
  have hNumeric : s.card - C.card + 1 ≤ 3 * independenceNumber G + 1 := by
    omega
  calc
    consistencyWidth G hnc ≤
        consistencyWidth (inducedSubgraph G s) hHnc := hTransfer
    _ ≤ (Finset.univ \ I).card + 1 := hBoundH
    _ = s.card - C.card + 1 := by rw [hComplement, hRcard]
    _ ≤ 3 * independenceNumber G + 1 := hNumeric

theorem consistencyWidth_le_min_independence_bounds
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) :
    consistencyWidth G hnc ≤
      min (3 * independenceNumber G)
        (Fintype.card V - independenceNumber G) + 1 := by
  have h₁ := consistencyWidth_le_three_mul_independenceNumber G hnc
  have h₂ := consistencyWidth_le_n_minus_independenceNumber G hnc
  omega

/-- Integer form of Corollary 5.3 for the strategy-side parameter. -/
theorem consistencyWidth_le_three_quarters_card_add_one
    {V : Type} [Fintype V] [DecidableEq V] (G : Graph V)
    (hnc : ¬ ThreeColorable G) :
    consistencyWidth G hnc ≤ 3 * Fintype.card V / 4 + 1 := by
  have hmin := consistencyWidth_le_min_independence_bounds G hnc
  have hα : min (3 * independenceNumber G)
      (Fintype.card V - independenceNumber G) ≤
      3 * Fintype.card V / 4 := by
    by_cases h : 4 * independenceNumber G ≤ Fintype.card V
    · have hleft : 3 * independenceNumber G ≤
          3 * Fintype.card V / 4 := by omega
      exact (min_le_left _ _).trans hleft
    · have hright : Fintype.card V - independenceNumber G ≤
          3 * Fintype.card V / 4 := by omega
      exact (min_le_right _ _).trans hright
  omega

/-- `K₄` has consistency width exactly four. The width-three strategy shows
that the general vertex-count bound is not the reason for this value, while
full-width failure and width monotonicity give the matching lower bound. -/
theorem consistencyWidth_completeGraph_four :
    consistencyWidth (CompleteGraph 4) completeGraph_four_notThreeColorable = 4 := by
  apply Nat.le_antisymm
  · exact consistencyWidth_le_card (CompleteGraph 4)
      completeGraph_four_notThreeColorable
  · have hstrategy : Nonempty (KStrategy (CompleteGraph 4) 3) :=
      completeGraph_has_threeStrategy 4
    have hnotle : ¬ consistencyWidth (CompleteGraph 4)
        completeGraph_four_notThreeColorable ≤ 3 := by
      intro hle
      have hno := (refutes_iff_consistencyWidth_le (CompleteGraph 4)
        completeGraph_four_notThreeColorable 3).2 hle
      exact hno hstrategy
    omega

end DynamicWidth
