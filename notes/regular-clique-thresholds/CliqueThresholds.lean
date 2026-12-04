import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed threshold gates for clique on a binary cycle

Each row is an independent pair. Consecutive rows are connected by one of the two
perfect matchings, and nonconsecutive rows are completely joined. A clique meeting
every row exists exactly when the cycle has even parity.

`SwarmCliqueCycle.clique_threshold_count` bounds the number of real threshold gates
needed by any Boolean output function to detect such a clique from graph edge bits.
`SwarmCliqueCycle.thirteen_thresholds` specializes the bound to 100 rows.
`SwarmCube.projected_parity_budget` applies separately to other literal projections.
-/

namespace SwarmCliqueCycle

/-- The cyclic successor; its argument witnesses that the row set is nonempty. -/
def next {k : ℕ} (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

/-- XOR of the first m edge labels, extended by zero bits beyond the input. -/
def prefixXor {k : ℕ} (x : Fin k → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => (prefixXor x m).xor (if h : m < k then x ⟨m,h⟩ else false)

def consistent {k : ℕ} (x : Fin k → Bool) (labels : Fin k → Bool) : Prop :=
  ∀ i, labels (next i) = (labels i).xor (x i)

/-- A solution propagates from the label of row zero by successive XORs. -/
private theorem propagate {k : ℕ} (hk : 0 < k) {x labels : Fin k → Bool}
    (h : consistent x labels) (m : ℕ) (hm : m < k) :
    labels ⟨m,hm⟩ = (labels ⟨0,hk⟩).xor (prefixXor x m) := by
  induction m with
  | zero => simp [prefixXor]
  | succ m ih =>
    have hm' : m < k := by omega
    have step := h (⟨m,hm'⟩ : Fin k)
    simpa [next, hm, prefixXor, hm', ih hm', Bool.xor_assoc] using step

theorem exists_consistent_iff {k : ℕ} (hk : 0 < k) (x : Fin k → Bool) :
    (∃ labels, consistent x labels) ↔ prefixXor x k = false := by
  constructor
  · rintro ⟨labels, h⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm : m < m+1 := by omega
    have endStep := h (⟨m,hm⟩ : Fin (m+1))
    have hend : labels ⟨0,hk⟩ = (labels ⟨0,hk⟩).xor (prefixXor x (m+1)) := by
      simpa [next, prefixXor, hm, propagate hk h m hm, Bool.xor_assoc] using endStep
    cases hv : labels ⟨0,hk⟩ <;> cases hp : prefixXor x (m+1) <;> simp_all
  · intro h
    refine ⟨fun i => prefixXor x i.val, ?_⟩
    intro i
    by_cases hi : i.val+1 < k
    · simp [next, hi, prefixXor, i.isLt]
    · have last : i.val+1 = k := by omega
      have hw : prefixXor x (i.val+1) = false := by rwa [last]
      simpa [next, hi, prefixXor, i.isLt] using hw.symm

/-- Adjacency of two distinct vertices in the two-label-per-row gadget. -/
def adjacent {k : ℕ} (x : Fin k → Bool) (u v : Fin k × Bool) : Prop :=
  u.1 ≠ v.1 ∧ (next u.1 = v.1 → v.2 = u.2.xor (x u.1)) ∧
    (next v.1 = u.1 → u.2 = v.2.xor (x v.1))

private theorem next_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : next i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hi : i.val+1 < k <;> simp [next, hi] at hv; omega

/-- A k-clique is an enumeration of k pairwise adjacent vertices. Distinct
indices cannot name the same row, so every row occurs precisely once. -/
theorem clique_iff_even {k : ℕ} (hk : 3 ≤ k) (x : Fin k → Bool) :
    (∃ v : Fin k → Fin k × Bool, ∀ i j, i ≠ j → adjacent x (v i) (v j)) ↔
      prefixXor x k = false := by
  rw [← exists_consistent_iff (by omega) x]
  constructor
  · rintro ⟨v, hv⟩
    let row := fun i => (v i).1
    have hinj : Function.Injective row := by
      intro i j eq
      by_contra ne
      exact (hv i j ne).1 eq
    have hsurj := (Finite.injective_iff_surjective).mp hinj
    choose idx hidx using hsurj
    refine ⟨fun i => (v (idx i)).2, ?_⟩
    intro i
    have diff : idx i ≠ idx (next i) := by
      intro eq
      have hrow := congrArg row eq
      rw [hidx, hidx] at hrow
      exact next_ne (by omega) i hrow.symm
    have hedge := (hv _ _ diff).2.1
    have hi : (v (idx i)).1 = i := hidx i
    have hn : (v (idx (next i))).1 = next i := hidx _
    rw [hi, hn] at hedge
    exact hedge rfl
  · rintro ⟨labels, hl⟩
    refine ⟨fun i => (i,labels i), ?_⟩
    intro i j hij
    refine ⟨hij, ?_, ?_⟩
    · intro (e : next i = j)
      exact (congrArg labels e).symm.trans (hl i)
    · intro (e : next j = i)
      exact (congrArg labels e).symm.trans (hl j)

def coreGraph {k : ℕ} (x : Fin k → Bool) : SimpleGraph (Fin k × Bool) where
  Adj := adjacent x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem not_cliqueFree_iff_even {k : ℕ} (hk : 3 ≤ k) (x : Fin k → Bool) :
    ¬ (coreGraph x).CliqueFree k ↔ prefixXor x k = false := by
  rw [SimpleGraph.not_cliqueFree_iff_top_isContained, ← clique_iff_even hk x]
  constructor
  · rintro ⟨f⟩
    exact ⟨f, fun _ _ hij => f.toHom.map_adj hij⟩
  · rintro ⟨v,hv⟩
    let f : SimpleGraph.Hom (SimpleGraph.completeGraph (Fin k)) (coreGraph x) :=
      ⟨v,fun h => hv _ _ h⟩
    refine ⟨f.toCopy ?_⟩
    intro i j eq
    by_contra neq
    exact (hv i j neq).1 (congrArg Prod.fst eq)

private theorem prefixXor_eq_card {k : ℕ} (S : Finset (Fin k)) (m : ℕ)
    (hm : m ≤ k) :
    prefixXor (fun i => decide (i ∈ S)) m =
      decide ((S.filter fun i => i.val < m).card % 2 = 1) := by
  induction m with
  | zero => simp [prefixXor]
  | succ m ih =>
    have hk : m < k := by omega
    let i : Fin k := ⟨m,hk⟩
    have hi : i.val = m := rfl
    rw [prefixXor, dite_eq_left hk, ih (by omega)]
    by_cases hs : i ∈ S
    · have heq : (S.filter fun j => j.val < m+1) =
          insert i (S.filter fun j => j.val < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hj,hlt⟩
          by_cases eq : j.val = m
          · exact Or.inl (Fin.ext (eq.trans hi.symm))
          · exact Or.inr ⟨hj,by omega⟩
        · rintro (rfl | ⟨hj,hlt⟩)
          · exact ⟨hs,by omega⟩
          · exact ⟨hj,by omega⟩
      have absent : i ∉ S.filter fun j => j.val < m := by simp [hi]
      rw [heq, Finset.card_insert_of_notMem absent]
      change (_ ^^ decide (i ∈ S)) = _
      simp [hs]
      by_cases hp : (S.filter fun j => j.val < m).card % 2 = 1 <;> simp [hp] <;> omega
    · have heq : (S.filter fun j => j.val < m+1) = S.filter fun j => j.val < m := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj,hlt⟩
          have hne : j.val ≠ m := fun eq => hs (Fin.ext (eq.trans hi.symm) ▸ hj)
          exact ⟨hj,by omega⟩
        · rintro ⟨hj,hlt⟩
          exact ⟨hj,by omega⟩
      rw [heq]
      change (_ ^^ decide (i ∈ S)) = _
      simp [hs]

theorem xor_membership {k : ℕ} (S : Finset (Fin k)) :
    prefixXor (fun i => decide (i ∈ S)) k = decide (S.card % 2 = 1) := by
  simpa using prefixXor_eq_card S k le_rfl

theorem core_cliqueFree_iff_odd {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin k)) :
    (coreGraph (fun i => decide (i ∈ S))).CliqueFree k ↔ S.card % 2 = 1 := by
  have h := not_cliqueFree_iff_even hk (fun i => decide (i ∈ S))
  rw [xor_membership] at h
  simpa using not_congr h

end SwarmCliqueCycle

namespace SwarmCube

abbrev Cube (n : ℕ) := Finset (Fin n)

def boundary {n : ℕ} (f : Cube n → Bool) : ℕ :=
  (Finset.univ.filter (fun e : Cube n × Fin n =>
    e.2 ∉ e.1 ∧ f e.1 ≠ f (insert e.2 e.1))).card

private theorem countPairs {n : ℕ} (p : Cube n → Fin n → Prop) [DecidableRel p] :
    ((Finset.univ.filter (fun e : Cube n × Fin n => p e.1 e.2)).card : ℤ) =
      ∑ s : Cube n, ((Finset.univ.filter (p s)).card : ℤ) := by
  classical
  simp only [Finset.natCast_card_filter, Fintype.sum_prod_type]

private theorem upToDown {n : ℕ} (f : Cube n → Bool) :
    (Finset.univ.filter (fun e : Cube n × Fin n =>
      e.2 ∉ e.1 ∧ f (insert e.2 e.1) = true)).card =
    (Finset.univ.filter (fun e : Cube n × Fin n => e.2 ∈ e.1 ∧ f e.1 = true)).card := by
  classical
  refine Finset.card_bij' (fun e _ => (insert e.2 e.1, e.2)) (fun e _ => (e.1.erase e.2,e.2)) ?_ ?_ ?_ ?_
  · rintro ⟨s,i⟩ h
    simpa using (Finset.mem_filter.mp h).2.2
  · rintro ⟨s,i⟩ h
    obtain ⟨hi,hf⟩ := (Finset.mem_filter.mp h).2
    simp_all
  · rintro ⟨s,i⟩ h
    obtain ⟨hi,_⟩ := (Finset.mem_filter.mp h).2
    simpa using Finset.erase_insert hi
  · rintro ⟨s,i⟩ h
    obtain ⟨hi,_⟩ := (Finset.mem_filter.mp h).2
    simpa using Finset.insert_erase hi

private theorem divergence {n : ℕ} (f : Cube n → Bool) (hf : Monotone f) :
    (boundary f : ℤ) = ∑ s : Cube n, if f s = true then (2 * (s.card : ℤ) - n) else 0 := by
  classical
  have first : (boundary f : ℤ) =
      ((Finset.univ.filter (fun e : Cube n × Fin n => e.2 ∉ e.1 ∧ f (insert e.2 e.1) = true)).card : ℤ)
      - ((Finset.univ.filter (fun e : Cube n × Fin n => e.2 ∉ e.1 ∧ f e.1 = true)).card : ℤ) := by
    unfold boundary
    simp only [Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨s,i⟩ _
    have hm := hf (Finset.subset_insert i s)
    by_cases hi : i ∈ s <;> cases h₁ : f s <;> cases h₂ : f (insert i s) <;> simp_all [Bool.le_iff_imp]
  rw [first, upToDown, countPairs (fun s i => i ∈ s ∧ f s = true),
    countPairs (fun s i => i ∉ s ∧ f s = true), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : f s = true
  ·
    have hkeep : (Finset.univ.filter (fun i : Fin n => i ∈ s)) = s := by ext; simp
    have hdrop : (Finset.univ.filter (fun i : Fin n => i ∉ s)) = Finset.univ \ s := by ext; simp
    have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
    simp [h, hkeep, hdrop, Finset.card_sdiff_of_subset (Finset.subset_univ s), Nat.cast_sub hs]
    ring
  · simp [h]

def majority (n : ℕ) (s : Cube n) : Bool := decide (n / 2 < s.card)

private theorem majority_mono (n : ℕ) : Monotone (majority n) := by
  intro a b h
  have := Finset.card_le_card h
  simp only [majority, Bool.le_iff_imp, decide_eq_true_eq]
  omega

theorem boundary_le_majority {n : ℕ} (f : Cube n → Bool) (hf : Monotone f) :
    boundary f ≤ boundary (majority n) := by
  apply Int.ofNat_le.mp
  rw [divergence f hf, divergence _ (majority_mono n)]
  apply Finset.sum_le_sum
  intro s _
  by_cases h : n / 2 < s.card <;> cases _hb : f s <;> simp [majority,h] <;> omega

end SwarmCube

namespace SwarmCube

/-- Edges crossing strict majority run precisely from rank ⌊n/2⌋ to the next rank. -/
theorem majority_boundary_exact (n : ℕ) :
    boundary (majority n) = n.choose (n / 2) * (n - n / 2) := by
  classical
  have crossing (s : Cube n) (i : Fin n) :
      (i ∉ s ∧ majority n s ≠ majority n (insert i s)) ↔
        (s.card = n / 2 ∧ i ∉ s) := by
    by_cases hi : i ∈ s
    · simp [hi]
    · simp only [hi, not_false_eq_true, true_and, and_true, majority,
        Finset.card_insert_of_notMem hi, ne_eq, decide_eq_decide]
      omega
  have rows (s : Cube n) :
      (∑ i : Fin n, if s.card = n / 2 ∧ i ∉ s then 1 else 0) =
        if s.card = n / 2 then n - n / 2 else 0 := by
    by_cases h : s.card = n / 2
    · simp only [h, true_and, ite_true]
      rw [← Finset.card_filter]
      have hc : (Finset.univ.filter (fun i : Fin n => i ∉ s)) = Finset.univ \ s := by
        ext i; simp
      rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ s)]
      simp [h]
    · simp [h]
  unfold boundary
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [crossing, rows]
  rw [← Finset.sum_filter]
  have ranks : (Finset.univ.filter (fun s : Cube n => s.card = n / 2)) =
      (Finset.univ : Finset (Fin n)).powersetCard (n / 2) := by
    ext s; simp [Finset.mem_powersetCard]
  simp [ranks]

end SwarmCube

open scoped symmDiff

namespace SwarmCube

variable {n : ℕ}

private def flipEdge (A : Finset (Fin n)) (e : Finset (Fin n) × Fin n) :
    Finset (Fin n) × Fin n := (e.1 ∆ A.erase e.2, e.2)

private theorem flipEdge_invol (A : Finset (Fin n)) :
    Function.Involutive (flipEdge A) := by
  rintro ⟨S,i⟩
  simp [flipEdge]

private theorem flipEdge_ends (A S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    i ∉ S ∆ A.erase i ∧
    (if i ∈ A then
       S ∆ A = insert i (S ∆ A.erase i) ∧ (insert i S) ∆ A = S ∆ A.erase i
     else
       S ∆ A = S ∆ A.erase i ∧ (insert i S) ∆ A = insert i (S ∆ A.erase i)) := by
  constructor
  · simp [Finset.mem_symmDiff, hi]
  · split <;> rename_i h
    all_goals
      constructor <;> ext j <;> by_cases hj : j = i
      all_goals first | subst j; simp [Finset.mem_symmDiff, h, hi] |
                          simp [Finset.mem_symmDiff, h, hj]

/-- Flipping any subset of coordinates preserves the number of cube edges cut by a Boolean gate. -/
theorem boundary_coord_flip (A : Finset (Fin n)) (f : Finset (Fin n) → Bool) :
    ((Finset.univ : Finset (Finset (Fin n) × Fin n)).filter (fun e =>
      e.2 ∉ e.1 ∧ f (e.1 ∆ A) ≠ f ((insert e.2 e.1) ∆ A))).card =
    ((Finset.univ : Finset (Finset (Fin n) × Fin n)).filter (fun e =>
      e.2 ∉ e.1 ∧ f e.1 ≠ f (insert e.2 e.1))).card := by
  classical
  apply Finset.card_bij (fun e _ => flipEdge A e)
  · rintro ⟨S,i⟩ h
    obtain ⟨hi, hf⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨hnew, hends⟩ := flipEdge_ends A S i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew, ?_⟩
    change f (S ∆ A.erase i) ≠ f (insert i (S ∆ A.erase i))
    split at hends
    · rw [hends.1,hends.2] at hf
      exact Ne.symm hf
    · rwa [hends.1,hends.2] at hf
  · exact fun _ _ _ _ heq => (flipEdge_invol A).injective heq
  · rintro ⟨S,i⟩ h
    obtain ⟨hi,hf⟩ := (Finset.mem_filter.mp h).2
    refine ⟨flipEdge A (S,i), ?_, flipEdge_invol A _⟩
    obtain ⟨hnew,_⟩ := flipEdge_ends A S i hi
    obtain ⟨_,hends⟩ := flipEdge_ends A (S ∆ A.erase i) i hnew
    have he : (S ∆ A.erase i) ∆ A.erase i = S := by simp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew, ?_⟩
    change f ((S ∆ A.erase i) ∆ A) ≠ f ((insert i (S ∆ A.erase i)) ∆ A)
    split at hends
    · rw [hends.1,hends.2,he]
      exact Ne.symm hf
    · rwa [hends.1,hends.2,he]

/-- A real-weighted affine threshold, with its cutoff absorbing the affine offset. -/
noncomputable def signedThreshold (w : Fin n → ℝ) (t : ℝ) (S : Finset (Fin n)) : Bool := by
  classical
  exact decide (t ≤ ∑ j : Fin n, if j ∈ S then w j else 0)

noncomputable def negativeCoords (w : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => w i < 0)

/-- Under reflection of exactly the negative coordinates, a signed affine threshold is monotone. -/
theorem signedThreshold_mono_flip (w : Fin n → ℝ) (t : ℝ) :
    Monotone (fun S : Finset (Fin n) => signedThreshold w t (S ∆ negativeCoords w)) := by
  classical
  intro S T hST
  have hs : (∑ j : Fin n, if j ∈ S ∆ negativeCoords w then w j else 0) ≤
      (∑ j : Fin n, if j ∈ T ∆ negativeCoords w then w j else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hjS : j ∈ S
    · have hjT := hST hjS
      simp [Finset.mem_symmDiff, hjS, hjT]
    · by_cases hjT : j ∈ T <;> by_cases hn : w j < 0
      all_goals simp [Finset.mem_symmDiff, negativeCoords, hjS, hjT, hn]
      all_goals linarith
  simp only [signedThreshold, Bool.le_iff_imp, decide_eq_true_eq]
  exact fun ht => ht.trans hs

end SwarmCube

namespace SwarmCube

/-- An edge of a graph projection is fixed, an input bit, or its complement. -/
inductive CubeLiteral (n : ℕ) where
  | fixed (value : Bool)
  | pos (i : Fin n)
  | neg (i : Fin n)

variable {n m : ℕ}

def CubeLiteral.eval : CubeLiteral n → Finset (Fin n) → Bool
  | .fixed value, _ => value
  | .pos i, S => decide (i ∈ S)
  | .neg i, S => decide (i ∉ S)

/-- Enabled output coordinates of a literal projection. -/
def literalProjection (L : Fin m → CubeLiteral n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e => (L e).eval S

private def CubeLiteral.offset (w : ℝ) : CubeLiteral n → ℝ
  | .fixed true | .neg _ => w
  | .fixed false | .pos _ => 0

private def CubeLiteral.slope (w : ℝ) : CubeLiteral n → Fin n → ℝ
  | .fixed _, _ => 0
  | .pos i, j => if j = i then w else 0
  | .neg i, j => if j = i then -w else 0

private theorem CubeLiteral.weighted_eval (l : CubeLiteral n) (w : ℝ) (S : Finset (Fin n)) :
    (if l.eval S then w else 0) = l.offset w + ∑ j ∈ S, l.slope w j := by
  classical
  cases l with
  | fixed value => cases value <;> simp [eval, offset, slope]
  | pos i => by_cases hi : i ∈ S <;> simp [eval, offset, slope, hi]
  | neg i => by_cases hi : i ∈ S <;> simp [eval, offset, slope, hi]

/-- Real affine thresholds are closed under projections by constants and signed literals.
Repeated and complementary occurrences of a bit contribute to the same coefficient. -/
theorem signedThreshold_literalProjection (L : Fin m → CubeLiteral n)
    (w : Fin m → ℝ) (t : ℝ) :
    ∃ (w' : Fin n → ℝ) (t' : ℝ), ∀ S,
      signedThreshold w t (literalProjection L S) = signedThreshold w' t' S := by
  classical
  let bias := ∑ e : Fin m, (L e).offset (w e)
  let w' := fun j : Fin n => ∑ e : Fin m, (L e).slope (w e) j
  refine ⟨w', t-bias, fun S => ?_⟩
  have hscore : (∑ e : Fin m, if e ∈ literalProjection L S then w e else 0) =
      bias + ∑ j ∈ S, w' j := by
    simp only [literalProjection, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [CubeLiteral.weighted_eval]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hsum : (∑ j : Fin n, if j ∈ S then w' j else 0) = ∑ j ∈ S, w' j := by
    rw [← Finset.sum_filter]
    simp
  simp only [signedThreshold, decide_eq_decide, hscore, hsum]
  constructor <;> intro h <;> linarith

end SwarmCube

namespace SwarmCube

open Finset

/-- Each undirected cube edge is represented once, from the set missing its varying coordinate. -/
def cubeEdges (n : ℕ) : Finset (Finset (Fin n) × Fin n) :=
  univ.filter fun e => e.2 ∉ e.1

def cutEdges {n : ℕ} (gate : Finset (Fin n) → Bool) : Finset (Finset (Fin n) × Fin n) :=
  univ.filter fun e => e.2 ∉ e.1 ∧ gate e.1 ≠ gate (insert e.2 e.1)

theorem cubeEdges_card (n : ℕ) : (cubeEdges n).card = n * 2 ^ (n - 1) := by
  classical
  have fiber (i : Fin n) :
      ((cubeEdges n).filter fun e => e.2 = i) = ((univ.erase i).powerset ×ˢ {i}) := by
    ext ⟨s,j⟩
    simp [cubeEdges, Finset.subset_erase, and_comm]
    aesop
  calc
    _ = ∑ i : Fin n, ((cubeEdges n).filter fun e => e.2 = i).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp [fiber, card_erase_of_mem]

/-- No constraints on the Boolean output function. -/
theorem parity_edge_budget {n b cap : ℕ}
    (gate : Fin b → Finset (Fin n) → Bool) (output : (Fin b → Bool) → Bool)
    (computes : ∀ s, output (fun j => gate j s) = decide (s.card % 2 = 1))
    (budget : ∀ j, (cutEdges (gate j)).card ≤ cap) :
    n * 2 ^ (n - 1) ≤ b * cap := by
  classical
  have covers : cubeEdges n ⊆ univ.biUnion (fun j => cutEdges (gate j)) := by
    intro e he
    have missing := (mem_filter.mp he).2
    rcases e with ⟨s,i⟩
    change i ∉ s at missing
    have diff : ∃ j, gate j s ≠ gate j (insert i s) := by
      by_contra! hall
      have eqv := congrArg output (funext hall)
      rw [computes, computes, card_insert_of_notMem missing] at eqv
      by_cases h : s.card % 2 = 1 <;> simp [h] at eqv <;> omega
    obtain ⟨j,hj⟩ := diff
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, missing, hj⟩⟩
  calc
    _ = (cubeEdges n).card := (cubeEdges_card n).symm
    _ ≤ _ := card_le_card covers
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ : Fin b, cap := sum_le_sum fun j _ => budget j
    _ = _ := by simp

end SwarmCube

namespace SwarmCliqueCycle

open SwarmCube

private theorem no_two_cycle {k : ℕ} (hk : 3 ≤ k) (i j : Fin k)
    (h : next i = j) : next j ≠ i := by
  intro h'
  have h₁ := congrArg Fin.val h
  have h₂ := congrArg Fin.val h'
  have hi := i.isLt
  have hj := j.isLt
  by_cases a : i.val + 1 < k <;> by_cases b : j.val + 1 < k <;>
    simp [next,a,b] at h₁ h₂ <;> omega

/-- The edge on a neighboring pair of rows reads one bit; all other edges are constant. -/
def edgeLiteral {k : ℕ} (u v : Fin k × Bool) : CubeLiteral k :=
  if u.1 = v.1 then .fixed false
  else if next u.1 = v.1 then (if u.2 = v.2 then .neg u.1 else .pos u.1)
  else if next v.1 = u.1 then (if u.2 = v.2 then .neg v.1 else .pos v.1)
  else .fixed true

theorem edgeLiteral_correct {k : ℕ} (hk : 3 ≤ k) (s : Finset (Fin k))
    (u v : Fin k × Bool) :
    (edgeLiteral u v).eval s = true ↔ adjacent (fun i => decide (i ∈ s)) u v := by
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  by_cases eq : i = j
  · simp [edgeLiteral, adjacent, eq, CubeLiteral.eval]
  by_cases fw : next i = j
  · have bw := no_two_cycle hk i j fw
    cases a <;> cases b <;> by_cases bit : i ∈ s <;>
      simp [edgeLiteral, adjacent, eq, fw, bw, CubeLiteral.eval, bit]
  by_cases bw : next j = i
  · cases a <;> cases b <;> by_cases bit : j ∈ s <;>
      simp [edgeLiteral, adjacent, eq, fw, bw, CubeLiteral.eval, bit]
  · simp [edgeLiteral, adjacent, eq, fw, bw, CubeLiteral.eval]

end SwarmCliqueCycle

namespace SwarmCube

open scoped symmDiff

/-- A signed threshold cannot cut more cube edges than a majority gate. -/
theorem signedThreshold_boundary_le_majority {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    (cutEdges (signedThreshold w t)).card ≤ boundary (majority n) := by
  rw [cutEdges, ← boundary_coord_flip (negativeCoords w) (signedThreshold w t)]
  exact boundary_le_majority _ (signedThreshold_mono_flip w t)

/-- The bottom gates may use repeated, complemented or constant input coordinates.
The output can be any Boolean function of those gates. -/
theorem projected_parity_budget {k m b : ℕ} (literals : Fin m → CubeLiteral k)
    (weights : Fin b → Fin m → ℝ) (cutoffs : Fin b → ℝ)
    (output : (Fin b → Bool) → Bool)
    (correct : ∀ s, output (fun j => signedThreshold (weights j) (cutoffs j)
      (literalProjection literals s)) = decide (s.card % 2 = 1)) :
    k * 2 ^ (k-1) ≤ b * boundary (majority k) := by
  classical
  apply parity_edge_budget (fun j s => signedThreshold (weights j) (cutoffs j)
    (literalProjection literals s)) output correct
  intro j
  obtain ⟨w,t,h⟩ := signedThreshold_literalProjection literals (weights j) (cutoffs j)
  rw [funext h]
  exact signedThreshold_boundary_le_majority w t

end SwarmCube

namespace SwarmCliqueCycle

open SwarmCube

abbrev Vertex (k : ℕ) := Fin k × Bool

/-- List the present edge coordinates in any chosen labeling of the inputs. -/
noncomputable def coreInput {k m : ℕ} (pairs : Fin m → Vertex k × Vertex k)
    (s : Finset (Fin k)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e =>
    (coreGraph (fun i => decide (i ∈ s))).Adj (pairs e).1 (pairs e).2

theorem coreInput_eq_projection {k m : ℕ} (hk : 3 ≤ k)
    (pairs : Fin m → Vertex k × Vertex k) (s : Finset (Fin k)) :
    coreInput pairs s = literalProjection (fun e => edgeLiteral (pairs e).1 (pairs e).2) s := by
  classical
  ext e
  simp only [coreInput, literalProjection, Finset.mem_filter, Finset.mem_univ, true_and]
  exact
    (edgeLiteral_correct hk s (pairs e).1 (pairs e).2).symm

/-- A lower bound for an actual classifier on graph edge coordinates.
The top gate can be any Boolean map with the bottom gates as its only inputs. -/
theorem core_clique_gate_budget {k m b : ℕ} (hk : 3 ≤ k)
    (pairs : Fin m → Vertex k × Vertex k)
    (weights : Fin b → Fin m → ℝ) (cutoffs : Fin b → ℝ)
    (output : (Fin b → Bool) → Bool)
    (correct : ∀ s, output (fun j => signedThreshold (weights j) (cutoffs j)
      (coreInput pairs s)) = true ↔ ¬ (coreGraph (fun i => decide (i ∈ s))).CliqueFree k) :
    k * 2 ^ (k-1) ≤ b * boundary (majority k) := by
  classical
  apply projected_parity_budget (fun e => edgeLiteral (pairs e).1 (pairs e).2)
    weights cutoffs (fun ys => !(output ys))
  intro s
  rw [← coreInput_eq_projection hk pairs s]
  have h := correct s
  rw [core_cliqueFree_iff_odd hk s] at h
  cases hval : output (fun j => signedThreshold (weights j) (cutoffs j) (coreInput pairs s)) <;>
    simp_all

end SwarmCliqueCycle

namespace SwarmCliqueCycle

open SwarmCube

/-- Explicit middle-layer binomial bound, valid for all cycle sizes at least three. -/
theorem clique_threshold_count {k m b : ℕ} (hk : 3 ≤ k)
    (pairs : Fin m → Vertex k × Vertex k)
    (weights : Fin b → Fin m → ℝ) (cutoffs : Fin b → ℝ)
    (output : (Fin b → Bool) → Bool)
    (correct : ∀ s, output (fun j => signedThreshold (weights j) (cutoffs j)
      (coreInput pairs s)) = true ↔ ¬ (coreGraph (fun i => decide (i ∈ s))).CliqueFree k) :
    k * 2 ^ (k-1) ≤ b * (k.choose (k/2) * (k - k/2)) := by
  simpa only [majority_boundary_exact] using core_clique_gate_budget hk pairs weights cutoffs output correct

/-- The 100-pair core alone already forces thirteen bottom gates. -/
theorem thirteen_thresholds {m b : ℕ}
    (pairs : Fin m → Vertex 100 × Vertex 100)
    (weights : Fin b → Fin m → ℝ) (cutoffs : Fin b → ℝ)
    (output : (Fin b → Bool) → Bool)
    (correct : ∀ s, output (fun j => signedThreshold (weights j) (cutoffs j)
      (coreInput pairs s)) = true ↔ ¬ (coreGraph (fun i => decide (i ∈ s))).CliqueFree 100) :
    13 ≤ b := by
  by_contra! small
  have h := clique_threshold_count (by decide : 3 ≤ 100) pairs weights cutoffs output correct
  have h' := h.trans (Nat.mul_le_mul_right _ (show b ≤ 12 by omega))
  have strict : 12 * (Nat.choose 100 50 * 50) < 100 * 2^99 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  exact (Nat.not_le_of_gt strict) h'

end SwarmCliqueCycle
