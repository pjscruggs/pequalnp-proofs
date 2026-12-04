import PEqualNP.Defs

-- Search uses the certificate engine adapted from open-goat/pequalnp-proofs V_meta_128516__k10 and the locally checked L-meta-130701 revision.

-- Search uses the certificate engine adapted from open-goat/pequalnp-proofs V_meta_128516__k10 and the locally checked L-meta-130701 revision.

namespace PEqualNP.Outside.Exact139106

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

section CanonicalLive

variable {α : Type} [DecidableEq α]

def safeLive (ops : α → α → Finset α) (g : α) : ℕ → Finset α → Finset α → Prop
  | 0, _, s => s = {g}
  | k + 1, seen, s => safeLive ops g k seen s ∨
      ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ seen ∧
        ∃ r : Finset α, s = insert a (insert b r) ∧
          safeLive ops g k (insert z seen) (insert z r)

def safeNext (ops : α → α → Finset α) (g : α) (k : ℕ) (seen s : Finset α) (z : α) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ z ∈ ops a b ∧ z ∉ seen ∧
    ∃ r : Finset α, s = insert a (insert b r) ∧ safeLive ops g k (insert z seen) (insert z r)

theorem safe_compress {ops : α → α → Finset α} {g : α} {k : ℕ} {available : Finset α}
    (h : build ops g k available) : ∃ s ⊆ available, safeLive ops g k available s := by
  induction k generalizing available with
  | zero => exact ⟨{g}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · by_cases known : z ∈ available
      · rw [Finset.insert_eq_of_mem known] at tail
        obtain ⟨s, hs, hrun⟩ := ih tail
        exact ⟨s, hs, Or.inl hrun⟩
      obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases hzmem : z ∈ t
      · let r := t.erase z
        have hr : r ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b r)
        refine ⟨s, Finset.insert_subset ha (Finset.insert_subset hb hr),
          Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz, known, r, rfl, ?_⟩⟩
        simpa [r, Finset.insert_erase hzmem] using hrun
      · have sub : t ⊆ available := fun u hu =>
          (Finset.mem_insert.mp (ht hu)).resolve_left (fun e => hzmem (e ▸ hu))
        have remove_unused {n : ℕ} {history : Finset α} {s : Finset α}
            (hh : safeLive ops g n history s) {smaller : Finset α} (hsm : smaller ⊆ history) :
            safeLive ops g n smaller s := by
          induction n generalizing history s smaller with
          | zero => exact hh
          | succ n inner =>
            rcases hh with skip | ⟨a, ha, b, hb, hab, z, hz, fresh, r, eq, tail⟩
            · exact Or.inl (inner skip hsm)
            have sub' : insert z smaller ⊆ insert z history := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw
              · simp
              · exact Finset.mem_insert_of_mem (hsm hw)
            exact Or.inr ⟨a, ha, b, hb, hab, z, hz, fun hm => fresh (hsm hm), r, eq, inner tail sub'⟩
        exact ⟨t, sub, Or.inl (remove_unused hrun (fun _ h => Finset.mem_insert_of_mem h))⟩

theorem safe_ordinary {ops : α → α → Finset α} {g : α} {k : ℕ} {seen s : Finset α}
    (sub : s ⊆ seen) (h : safeLive ops g k seen s) : live ops g k s := by
  induction k generalizing seen s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hnew, r, eq, tail⟩
    · exact Or.inl (ih sub skip)
    refine Or.inr ⟨a, ha, b, hb, hab, z, hz, fun hz => hnew (sub hz), r, eq, ih ?_ tail⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp
    · exact Finset.mem_insert_of_mem (sub (by simp [eq, hw]))

theorem first_safe {ops : α → α → Finset α} {g : α} {k : ℕ} {seen s : Finset α}
    (h : safeLive ops g (k + 1) seen s) : s = {g} ∨ ∃ z, safeNext ops g k seen s z := by
  induction k with
  | zero =>
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hnew, r, eq, tail⟩
    · exact .inl h
    · exact .inr ⟨z, a, ha, b, hb, hab, hz, hnew, r, eq, tail⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hnew, r, eq, tail⟩
    · rcases ih skip with done | ⟨z, a, ha, b, hb, hab, hz, hnew, r, eq, tail⟩
      · exact .inl done
      · exact .inr ⟨z, a, ha, b, hb, hab, hz, hnew, r, eq, Or.inl tail⟩
    · exact .inr ⟨z, a, ha, b, hb, hab, hz, hnew, r, eq, tail⟩

theorem minimal_safe {ops : α → α → Finset α} {g : α} {k : ℕ} {seen s : Finset α}
    (priority : α → ℕ) (h : safeLive ops g (k + 1) seen s) : s = {g} ∨
      ∃ z, safeNext ops g k seen s z ∧ ∀ y, safeNext ops g k seen s y → priority z ≤ priority y := by
  classical
  rcases first_safe h with done | ⟨u, hu⟩
  · exact .inl done
  let feasible (m : ℕ) := ∃ w, safeNext ops g k seen s w ∧ priority w = m
  have exists_feasible : ∃ m, feasible m := ⟨priority u, u, hu, rfl⟩
  obtain ⟨z, hz, he⟩ := Nat.find_spec exists_feasible
  refine .inr ⟨z, hz, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' exists_feasible ⟨y, hy, rfl⟩

theorem safe_swap {ops : α → α → Finset α} {g : α} {k : ℕ} {seen s r : Finset α} {a b z y : α}
    (sub : s ⊆ seen) (hab : a ≠ b)
    (hz : z ∈ ops a b) (fresh : z ∉ seen) (eq : s = insert a (insert b r))
    (second : ∃ u ∈ insert z r, ∃ v ∈ insert z r, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧
      y ∈ ops u v ∧ y ∉ insert z seen ∧ ∃ r', insert z r = insert u (insert v r') ∧
        safeLive ops g k (insert y (insert z seen)) (insert y r')) :
    safeNext ops g (k + 1) seen s y := by
  obtain ⟨u, hu, v, hv, huv, hzu, hzv, hy, hf, r', hs, tail⟩ := second
  have hys : y ∉ seen := fun hw => hf (Finset.mem_insert_of_mem hw)
  have hyz : y ≠ z := fun h => hf (by simp [h])
  have hu' : u ∈ r := (Finset.mem_insert.mp hu).resolve_left hzu
  have hv' : v ∈ r := (Finset.mem_insert.mp hv).resolve_left hzv
  have hr : r ⊆ seen := fun w hw => sub (by simp [eq, hw])
  have hzr : z ∉ r := fun hz => fresh (hr hz)
  have hzr' : z ∈ r' := by
    have hin : z ∈ insert u (insert v r') := hs ▸ (Finset.mem_insert_self _ _)
    simpa [hzu.symm, hzv.symm] using hin
  let q := r'.erase z
  have hr' : r' = insert z q := (Finset.insert_erase hzr').symm
  have hmiddle : r = insert u (insert v q) := by
    have he := congrArg (fun t : Finset α => t.erase z) hs
    simpa [q, hzr, hzu, hzv, Finset.erase_insert_of_ne] using he
  have hs' : s = insert u (insert v (insert a (insert b q))) := by
    ext w
    simp only [eq, hmiddle, Finset.mem_insert]
    tauto
  refine ⟨u, by simp [eq, hu'], v, by simp [eq, hv'], huv, hy, hys,
    insert a (insert b q), hs', Or.inr ⟨a, by simp, b, by simp, hab, z, hz, ?_, insert y q, ?_, ?_⟩⟩
  · exact fun hm => (Finset.mem_insert.mp hm).elim (fun he => hyz he.symm) fresh
  · rw [Finset.insert_comm y a, Finset.insert_comm y b]
  · rwa [Finset.insert_comm z y seen, Finset.insert_comm z y q, ← hr']

end CanonicalLive

abbrev W := BitVec 160

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 80 := ((x >>> 80) ^^^ x).setWidth 80
def cuts (ws : List W) : BitVec 80 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 80) ++ (0 : BitVec 80)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 80) (w : W) : Prop :=
  w.getLsbD (80+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 80) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 80+i.val < 160 := by omega
  have hi' : i.val < 160 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 80) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 80)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

theorem bits_gate (f : Bool → Bool → Bool) (hf : ∀ x y, f x y = (x && y))
    (x y c : Bool) (h : f x c ≠ f y c) : f y c = y := by
  cases x <;> cases y <;> cases c <;> simp_all

theorem ops_left_sign {a b z : W} (hz : z ∈ basicOps a b) : ∃ flip : Bool,
    ∀ i : Fin 80, ¬ differs i b → differs i z →
      z.getLsbD i.val = Bool.xor (a.getLsbD i.val) flip := by
  have bounds (i : Fin 80) : (80 + i.val < 160) ∧ (i.val < 160) := by omega
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨false, fun i hb hd => ?_⟩
    simp only [differs, not_not] at hb
    simp only [differs, BitVec.getLsbD_and, hb] at hd
    simp only [BitVec.getLsbD_and, Bool.xor_false]
    exact bits_gate _ (fun _ _ => rfl) _ _ _ hd
  · refine ⟨false, fun i hb hd => ?_⟩
    simp only [differs, not_not] at hb
    simp only [differs, BitVec.getLsbD_or, hb] at hd
    simp only [BitVec.getLsbD_or, Bool.xor_false]
    apply (show ∀ x y c : Bool, (x || c) ≠ (y || c) → (y || c) = y by decide) _ _ _ hd
  · refine ⟨false, fun i hb hd => ?_⟩
    simp only [differs, not_not] at hb
    simp only [differs, BitVec.getLsbD_and, BitVec.getLsbD_not,
      (bounds i).1, (bounds i).2, decide_true, Bool.true_and, hb] at hd
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, (bounds i).2, decide_true,
      Bool.true_and, Bool.xor_false]
    exact bits_gate _ (fun _ _ => rfl) _ _ _ hd
  · refine ⟨true, fun i hb hd => ?_⟩
    simp only [differs, not_not] at hb
    simp only [differs, BitVec.getLsbD_and, BitVec.getLsbD_not,
      (bounds i).1, (bounds i).2, decide_true, Bool.true_and, hb] at hd
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, (bounds i).2, decide_true, Bool.true_and]
    apply (show ∀ x y c : Bool, (c && !x) ≠ (c && !y) →
      (c && !y) = Bool.xor y true by decide) _ _ _ hd

def twist (i j : Fin 80) (s : Finset W) : Prop :=
  ∃ w ∈ s, differs i w ∧ differs j w ∧ w.getLsbD i.val ≠ w.getLsbD j.val ∧
    ∀ v ∈ s, v ≠ w → ¬differs i v ∧ ¬differs j v

theorem no_twist {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) {s : Finset W}
    (h : live basicOps g n s) (hc : s.card = n + 1) (i j : Fin 80) : ¬twist i j s := by
  have hd : ∀ t, differs t g := by rcases hg with rfl | rfl <;> simp only [differs] <;> decide +kernel
  have di := hd i
  have dj := hd j
  induction n generalizing s with
  | zero =>
    change s = {g} at h
    subst s
    rintro ⟨w, hw, _, _, bad, _⟩
    rw [Finset.mem_singleton.mp hw] at bad
    have stable : ∀ p q : Fin 80, g.getLsbD p.val = g.getLsbD q.val := by
      rcases hg with rfl | rfl <;> decide +kernel
    exact bad (stable i j)
  | succ n ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hn, r, rfl, tail⟩
    · have small := live_card skip
      omega
    have haR : a ∉ r := by
      intro hh
      have hin : a ∈ insert b r := Finset.mem_insert_of_mem hh
      have hsize := Finset.card_insert_le b r
      rw [Finset.insert_eq_of_mem hin] at hc
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem (fun hmem => hn (by simp [hmem]))] at ht
      omega
    have hbR : b ∉ r := by
      intro hh
      rw [Finset.insert_eq_of_mem hh] at hc
      have hsize := Finset.card_insert_le a r
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem (fun hmem => hn (by simp [hmem]))] at ht
      omega
    have hzR : z ∉ r := fun hr => hn (by simp [hr])
    have hrc : (insert z r).card = n + 1 := by
      rw [Finset.card_insert_of_notMem hzR]
      rw [Finset.card_insert_of_notMem (show a ∉ insert b r by simp [hab, haR]),
        Finset.card_insert_of_notMem hbR] at hc
      omega
    have transport {x y : W} (hop : z ∈ basicOps x y)
        (hx : x ∉ r) (hy : x ≠ y) (wi : differs i x) (wj : differs j x)
        (sgn : x.getLsbD i.val ≠ x.getLsbD j.val)
        (other : ∀ w ∈ insert x (insert y r), w ≠ x → ¬differs i w ∧ ¬differs j w) :
        twist i j (insert z r) := by
      have hr : ∀ w ∈ r, ¬differs i w ∧ ¬differs j w := fun w hw =>
        other w (by simp [hw]) (fun eq => hx (eq ▸ hw))
      have oy := other y (by simp) hy.symm
      have zi : differs i z := by
        obtain ⟨w, hw, hd⟩ := live_separates (differs i) di (ops_differs i) tail
        rcases Finset.mem_insert.mp hw with eq | hrw
        · exact eq ▸ hd
        · exact ((hr w hrw).1 hd).elim
      have zj : differs j z := by
        obtain ⟨w, hw, hd⟩ := live_separates (differs j) dj (ops_differs j) tail
        rcases Finset.mem_insert.mp hw with eq | hrw
        · exact eq ▸ hd
        · exact ((hr w hrw).2 hd).elim
      obtain ⟨flip, uniform⟩ := ops_left_sign hop
      refine ⟨z, Finset.mem_insert_self _ _, zi, zj, ?_, fun w hw ne => hr w ((Finset.mem_insert.mp hw).resolve_left ne)⟩
      rw [uniform i oy.1 zi, uniform j oy.2 zj]
      cases flip <;> simpa using sgn
    intro bad
    apply ih tail hrc
    rcases bad with ⟨w, hw, wi, wj, sgn, other⟩
    rcases Finset.mem_insert.mp hw with eq | hw
    · subst w
      exact transport hz haR hab wi wj sgn other
    rcases Finset.mem_insert.mp hw with eq | hw
    · subst w
      exact transport (ops_swap a b ▸ hz) hbR hab.symm wi wj sgn (by simpa [Finset.insert_comm b a] using other)
    · refine ⟨w, Finset.mem_insert_of_mem hw, wi, wj, sgn, ?_⟩
      intro v hv hvw
      rcases Finset.mem_insert.mp hv with eq | hv
      · have oa := other a (by simp) (fun eq => haR (eq ▸ hw))
        have ob := other b (by simp) (fun eq => hbR (eq ▸ hw))
        subst v
        exact ⟨fun hi => (ops_differs i a b z hz hi).elim oa.1 ob.1,
          fun hj => (ops_differs j a b z hz hj).elim oa.2 ob.2⟩
      · exact other v (by simp [hv]) hvw

def agree (w : W) (other : BitVec 80) : Bool :=
  let unique := sep w &&& ~~~other
  let chosen := unique &&& w.setWidth 80
  chosen == 0 || chosen == unique

def consistent (ws : List W) : Bool :=
  (singles ws).all fun (w, rest) => agree w (cuts rest)

theorem singles_perm {α : Type} {ws : List α} {a : α} {rest : List α}
    (h : (a, rest) ∈ singles ws) : ws.Perm (a :: rest) := by
  induction ws generalizing rest with
  | nil => simp [singles] at h
  | cons w ws ih =>
    simp only [singles, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨b, bs⟩, hb, he⟩
    · exact .refl _
    · rcases he with ⟨rfl, rfl⟩
      exact (List.Perm.cons w (ih hb)).trans (.swap _ _ _)

theorem consistent_live {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W)
    (hn : ws.Nodup) (hc : ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    consistent ws = true := by
  apply List.all_eq_true.mpr
  rintro ⟨w, rest⟩ hm
  have hp := singles_perm hm
  have unique (i : Fin 80) : (sep w &&& ~~~cuts rest).getLsbD i.val = true ↔
      differs i w ∧ ∀ u ∈ rest, ¬differs i u := by
    have hx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    have hs : (sep w).getLsbD i.val = true ↔ differs i w := by
      simp [sep, i.isLt, differs, Nat.add_comm, hx]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true (b := (cuts rest).getLsbD i.val),
      cuts_spec, hs, not_exists, not_and]
  have hnt := no_twist hg n h ((List.toFinset_card_of_nodup hn).trans hc)
  let u := sep w &&& ~~~cuts rest
  let selected := u &&& w.setWidth 80
  change (selected == 0 || selected == u) = true
  by_contra! no
  have hn' : (selected == 0 || selected == u) = false := Bool.eq_false_iff.mpr no
  have nz : selected ≠ 0 := by simpa using (Bool.or_eq_false_iff.mp hn').1
  have nu : selected ≠ u := by simpa using (Bool.or_eq_false_iff.mp hn').2
  have getDiff {a b : BitVec 80} (hne : a ≠ b) : ∃ i : Fin 80, a.getLsbD i.val ≠ b.getLsbD i.val := by
    by_contra! all
    apply hne
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [BitVec.getLsbD_eq_getElem hi] using all ⟨i, hi⟩
  obtain ⟨i, hi⟩ := getDiff nz
  obtain ⟨j, hj⟩ := getDiff nu
  simp only [selected, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, i.isLt, j.isLt,
    decide_true, Bool.true_and] at hi hj
  have hi' : u.getLsbD i.val = true ∧ w.getLsbD i.val = true := by simpa using hi
  have hj' : u.getLsbD j.val = true ∧ w.getLsbD j.val = false := by
    cases h1 : u.getLsbD j.val <;> cases h2 : w.getLsbD j.val <;> simp_all
  obtain ⟨di, ri⟩ := (unique i).mp hi'.1
  obtain ⟨dj, rj⟩ := (unique j).mp hj'.1
  apply hnt i j
  refine ⟨w, List.mem_toFinset.mpr (hp.mem_iff.mpr (by simp)), di, dj, by simp [hi'.2, hj'.2], ?_⟩
  intro a ha ne
  have har := (List.mem_cons.mp (hp.mem_iff.mp (List.mem_toFinset.mp ha))).resolve_left ne
  exact ⟨ri a har, rj a har⟩

def twistAt (s : Finset W) (w : W) (i j : Fin 80) : Prop :=
  w ∈ s ∧ differs i w ∧ differs j w ∧
    w.getLsbD i.val ≠ w.getLsbD j.val ∧
    ∀ v ∈ s, v ≠ w → ¬differs i v ∧ ¬differs j v

def afterWire (a b z w : W) : W := if w = a ∨ w = b then z else w

theorem twistAt_transport {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ}
    {a b z w : W} {r : Finset W} (hab : a ≠ b) (hz : z ∈ basicOps a b)
    (_fresh : z ∉ insert a (insert b r)) (tail : live basicOps g k (insert z r))
    {i j : Fin 80} (h : twistAt (insert a (insert b r)) w i j)
    (notKept : w = a ∨ w = b → w ∉ r) :
    twistAt (insert z r) (afterWire a b z w) i j := by
  have hd : ∀ t : Fin 80, differs t g := by
    rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  have transfer {x y : W} (hop : z ∈ basicOps x y) (hx : x ∉ r) (hy : x ≠ y)
      (q : twistAt (insert x (insert y r)) x i j) : twistAt (insert z r) z i j := by
    obtain ⟨_, wi, wj, sgn, other⟩ := q
    have hr : ∀ v ∈ r, ¬differs i v ∧ ¬differs j v := fun v hv =>
      other v (by simp [hv]) (fun eq => hx (eq ▸ hv))
    have oy := other y (by simp) hy.symm
    have zi : differs i z := by
      obtain ⟨v, hv, hvi⟩ := live_separates (differs i) (hd i) (ops_differs i) tail
      rcases Finset.mem_insert.mp hv with eq | hv
      · exact eq ▸ hvi
      · exact ((hr v hv).1 hvi).elim
    have zj : differs j z := by
      obtain ⟨v, hv, hvj⟩ := live_separates (differs j) (hd j) (ops_differs j) tail
      rcases Finset.mem_insert.mp hv with eq | hv
      · exact eq ▸ hvj
      · exact ((hr v hv).2 hvj).elim
    obtain ⟨flip, uniform⟩ := ops_left_sign hop
    refine ⟨by simp, zi, zj, ?_, fun v hv ne => hr v ((Finset.mem_insert.mp hv).resolve_left ne)⟩
    rw [uniform i oy.1 zi, uniform j oy.2 zj]
    cases flip <;> simpa using sgn
  by_cases ea : w = a
  · subst w
    simpa [afterWire] using transfer hz (notKept (Or.inl rfl)) hab h
  by_cases eb : w = b
  · subst w
    have h' : twistAt (insert b (insert a r)) b i j := by
      simpa only [Finset.insert_comm b a] using h
    simpa [afterWire] using transfer (ops_swap a b ▸ hz) (notKept (Or.inr rfl)) hab.symm h'
  obtain ⟨hw, wi, wj, sgn, other⟩ := h
  simp only [afterWire, ea, eb, or_self, ite_false]
  have hwR : w ∈ r := by simpa [ea, eb] using hw
  refine ⟨Finset.mem_insert_of_mem hwR, wi, wj, sgn, ?_⟩
  intro v hv ne
  rcases Finset.mem_insert.mp hv with eq | hv
  · have oa := other a (by simp) (Ne.symm ea)
    have ob := other b (by simp) (Ne.symm eb)
    subst v
    exact ⟨fun hi => (ops_differs i a b z hz hi).elim oa.1 ob.1,
      fun hj => (ops_differs j a b z hz hj).elim oa.2 ob.2⟩
  · exact other v (by simp [hv]) ne

theorem ops_rows_eq {a b z : W} (hz : z ∈ basicOps a b) {i j : ℕ}
    (hi : i < 160) (hj : j < 160)
    (ha : a.getLsbD i = a.getLsbD j) (hb : b.getLsbD i = b.getLsbD j) :
    z.getLsbD i = z.getLsbD j := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
      hi, hj, decide_true, Bool.true_and, ha, hb]

def markedBad (s : Finset W) : Prop :=
  ∃ (B : Finset W) (w : W) (i j : Fin 80), w ∈ B ∧ twistAt s w i j ∧
    (∀ v ∈ B, ∃ l r, twistAt s v l r) ∧
    ∀ v ∈ s, v ∉ B → v.getLsbD i.val = v.getLsbD j.val

theorem no_markedBad {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) {s : Finset W}
    (h : live basicOps g n s) (hc : n ≤ s.card) : ¬markedBad s := by
  have reject {k : ℕ} {t : Finset W} (ht : live basicOps g k t) (sz : t.card = k + 1)
      {v : W} {i j : Fin 80} : ¬twistAt t v i j := by
    intro bad
    exact no_twist hg k ht sz i j ⟨v, bad⟩
  induction n generalizing s with
  | zero =>
    obtain rfl : s = {g} := h
    rintro ⟨B,w,i,j,hw,bad,_,_⟩
    exact reject (k:=0) (t:={g}) rfl (by simp) bad
  | succ n ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, fresh, r, rfl, tail⟩
    · exact ih skip (by omega)
    intro ctx
    rcases ctx with ⟨B,w,i,j,hw,bad,marks,context⟩
    have hzR : z ∉ r := fun hh => fresh (by simp [hh])
    have sz : (insert z r).card = r.card + 1 := Finset.card_insert_of_notMem hzR
    have small := live_card tail
    have notBoth : ¬(a ∈ r ∧ b ∈ r) := by
      rintro ⟨haR,hbR⟩
      have eq : insert a (insert b r) = r := by simp [Finset.insert_eq_of_mem,haR,hbR]
      rw [eq] at hc
      omega
    have final {v : W} (honly : ∀ u ∈ B, u = v) : False := by
      have hcross : ∀ u ∈ insert a (insert b r), u.getLsbD i.val = u.getLsbD (80+j.val) := by
        intro u hu
        by_cases eq : u = w
        · subst u
          have c := bad.2.2.2.1
          have d := bad.2.2.1
          unfold differs at d
          generalize w.getLsbD i.val = l at c ⊢
          generalize w.getLsbD j.val = t at c d
          generalize w.getLsbD (80+j.val) = q at d ⊢
          cases l <;> cases t <;> cases q <;> simp_all
        · have out : u ∉ B := fun h => eq ((honly u h).trans (honly w hw).symm)
          have hh := (bad.2.2.2.2 u hu eq).2
          exact (context u hu out).trans (by simpa [differs, eq_comm] using hh)
      have diagonally : ∀ a b : Fin 80, g.getLsbD a.val ≠ g.getLsbD (80+b.val) := by
        rcases hg with rfl | rfl <;> decide +kernel
      have hrun : live basicOps g (n+1) (insert a (insert b r)) := .inr ⟨a,ha,b,hb,hab,z,hz,fresh,r,rfl,tail⟩
      obtain ⟨u, hu, ne⟩ := live_separates
        (fun u => u.getLsbD i.val ≠ u.getLsbD (80+j.val)) (diagonally i j)
        (fun aa bb zz hzz hh => by
          by_contra! nh
          exact hh (ops_rows_eq hzz (by omega) (by omega) nh.1 nh.2)) hrun
      exact ne (hcross u hu)
    by_cases haR : a ∈ r
    · have hbR : b ∉ r := fun hh => notBoth ⟨haR,hh⟩
      have eq : (insert a (insert b r)).card = r.card+1 := by
        rw [Finset.insert_eq_of_mem (show a ∈ insert b r by simp [haR]), Finset.card_insert_of_notMem hbR]
      have full : (insert z r).card = n+1 := by omega
      apply final (v:=a)
      intro u hu
      by_contra ne
      obtain ⟨l,m,hm⟩ := marks u hu
      have cleared : u=a ∨ u=b → u ∉ r := by
        rintro (hh|rfl)
        · exact (ne hh).elim
        · exact hbR
      exact reject tail full (twistAt_transport hg hab hz fresh tail hm cleared)
    by_cases hbR : b ∈ r
    · have eq : (insert a (insert b r)).card = r.card+1 := by
        rw [Finset.insert_eq_of_mem hbR, Finset.card_insert_of_notMem haR]
      have full : (insert z r).card = n+1 := by omega
      apply final (v:=b)
      intro u hu
      by_contra ne
      obtain ⟨l,m,hm⟩ := marks u hu
      have cleared : u=a ∨ u=b → u ∉ r := by
        rintro (rfl|hh)
        · exact haR
        · exact (ne hh).elim
      exact reject tail full (twistAt_transport hg hab hz fresh tail hm cleared)
    · have eq : (insert a (insert b r)).card = r.card+2 := by
        rw [Finset.card_insert_of_notMem (show a ∉ insert b r by simp [hab,haR]),
          Finset.card_insert_of_notMem hbR]
      have enough : n ≤ (insert z r).card := by omega
      let m := afterWire a b z
      have transport {u : W} {l q : Fin 80} (hh : twistAt (insert a (insert b r)) u l q) :
          twistAt (insert z r) (m u) l q := by
        exact twistAt_transport hg hab hz fresh tail hh (by rintro (rfl|rfl) <;> assumption)
      apply ih tail enough
      refine ⟨B.image m,m w,i,j,Finset.mem_image_of_mem m hw,transport bad,?_,?_⟩
      · intro u hu
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨l,q,hq⟩ := marks v hv
        exact ⟨l,q,transport hq⟩
      · intro u hu out
        rcases Finset.mem_insert.mp hu with rfl | hu
        · have noA : a ∉ B := fun h => out (by simpa [m,afterWire] using Finset.mem_image_of_mem m h)
          have noB : b ∉ B := fun h => out (by simpa [m,afterWire] using Finset.mem_image_of_mem m h)
          exact ops_rows_eq hz (by omega) (by omega) (context a ha noA) (context b hb noB)
        · have euA : u ≠ a := fun eq => haR (eq ▸ hu)
          have euB : u ≠ b := fun eq => hbR (eq ▸ hu)
          have noU : u ∉ B := fun h => out (by simpa [m,afterWire,euA,euB] using Finset.mem_image_of_mem m h)
          exact context u (by simp [hu]) noU

abbrev SM := BitVec 80

def signPack (w : W) (other : SM) : W × SM × SM :=
  let u := sep w &&& ~~~other
  let lo := w.setWidth 80
  (w, u &&& lo, u &&& ~~~lo)

def bothSigns (m : W × SM × SM) : Bool := m.2.1 != 0 && m.2.2 != 0

def sameCtx : List W → SM → SM → Bool
  | [], p, n => p != 0 && n != 0
  | v :: vs, p, n =>
    (p != 0 && n != 0) &&
      (sameCtx vs (p &&& v.setWidth 80) (n &&& v.setWidth 80) ||
       sameCtx vs (p &&& ~~~(v.setWidth 80)) (n &&& ~~~(v.setWidth 80)))

def oneOK (ws : List W) : Bool :=
  let marks := (singles ws).map fun (v,r) => signPack v (cuts r)
  let outside := (marks.filter fun m => !bothSigns m).map Prod.fst
  !(marks.any fun m => bothSigns m && sameCtx outside m.2.1 m.2.2)

theorem exists_mask_bit (u : SM) (h : u ≠ 0) : ∃ i : Fin 80, u.getLsbD i.val = true := by
  by_contra! all
  apply h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi]
  have nope := all ⟨i,hi⟩
  cases eq : u.getLsbD i <;> simp_all

theorem sameCtx_sound (vs : List W) (p n : SM) (h : sameCtx vs p n = true) :
    ∃ i j : Fin 80, p.getLsbD i.val = true ∧ n.getLsbD j.val = true ∧
      ∀ v ∈ vs, v.getLsbD i.val = v.getLsbD j.val := by
  induction vs generalizing p n with
  | nil =>
    simp only [sameCtx, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨i,hi⟩ := exists_mask_bit p h.1
    obtain ⟨j,hj⟩ := exists_mask_bit n h.2
    exact ⟨i,j,hi,hj,by simp⟩
  | cons v vs ih =>
    simp only [sameCtx, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with one | zero
    · obtain ⟨i,j,hi,hj,rest⟩ := ih _ _ one
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, i.isLt, j.isLt,
        decide_true, Bool.true_and, Bool.and_eq_true] at hi hj
      refine ⟨i,j,hi.1,hj.1,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [hi.2, hj.2]
      · exact rest w hw
    · obtain ⟨i,j,hi,hj,rest⟩ := ih _ _ zero
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
        i.isLt, j.isLt, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
      refine ⟨i,j,hi.1,hj.1,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [hi.2, hj.2]
      · exact rest w hw

theorem signPack_twist {v : W} {ws r : List W} (perm : ws.Perm (v :: r)) {i j : Fin 80}
    (hi : (signPack v (cuts r)).2.1.getLsbD i.val = true)
    (hj : (signPack v (cuts r)).2.2.getLsbD j.val = true) : twistAt ws.toFinset v i j := by
  have u (l : Fin 80) : (sep v &&& ~~~cuts r).getLsbD l.val = true ↔
      differs l v ∧ ∀ x ∈ r, ¬differs l x := by
    have hx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    have hs : (sep v).getLsbD l.val = true ↔ differs l v := by
      simp [sep, l.isLt, differs, Nat.add_comm, hx]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, l.isLt, decide_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true (b := (cuts r).getLsbD l.val),
      cuts_spec, hs, not_exists, not_and]
  simp only [signPack, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
    i.isLt, j.isLt, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
  obtain ⟨di, ri⟩ := (u i).mp (by simpa [i.isLt] using hi.1)
  obtain ⟨dj, rj⟩ := (u j).mp (by simpa [j.isLt] using hj.1)
  refine ⟨List.mem_toFinset.mpr (perm.mem_iff.mpr (by simp)), di, dj, by simp [hi.2,hj.2], ?_⟩
  intro a ha ne
  have har := (List.mem_cons.mp (perm.mem_iff.mp (List.mem_toFinset.mp ha))).resolve_left ne
  exact ⟨ri a har, rj a har⟩

theorem oneOK_live {g : W} (hg : g = goal ∨ g = ~~~goal) (k : ℕ) (ws : List W)
    (hn : ws.Nodup) (hc : k ≤ ws.length) (h : live basicOps g k ws.toFinset) : oneOK ws = true := by
  classical
  let marks := (singles ws).map fun (v,r) => signPack v (cuts r)
  let outside := (marks.filter fun m => !bothSigns m).map Prod.fst
  let B := ((marks.filter bothSigns).map Prod.fst).toFinset
  change (!(marks.any fun m => bothSigns m && sameCtx outside m.2.1 m.2.2)) = true
  simp only [Bool.not_eq_true']
  by_contra q
  obtain ⟨m, hm, hh⟩ := List.any_eq_true.mp (by cases eq : (marks.any fun m => bothSigns m && sameCtx outside m.2.1 m.2.2) <;> simp_all)
  simp only [Bool.and_eq_true] at hh
  obtain ⟨both, same⟩ := hh
  obtain ⟨i,j,hi,hj,ctx⟩ := sameCtx_sound outside m.2.1 m.2.2 same
  have mk : ∀ m ∈ marks, ∃ r, ws.Perm (m.1 :: r) ∧ m = signPack m.1 (cuts r) := by
    intro m hm
    obtain ⟨⟨v,r⟩,hs,rfl⟩ := List.mem_map.mp hm
    exact ⟨r,singles_perm hs,rfl⟩
  have marked : ∀ v ∈ B, ∃ l r, twistAt ws.toFinset v l r := by
    intro v hv
    obtain ⟨n,hn,hv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨hmem,sgn⟩ := List.mem_filter.mp hn
    obtain ⟨r,hperm,heq⟩ := mk n hmem
    simp only [bothSigns, Bool.and_eq_true] at sgn
    obtain ⟨i,hi⟩ := exists_mask_bit n.2.1 (bne_iff_ne.mp sgn.1)
    obtain ⟨j,hj⟩ := exists_mask_bit n.2.2 (bne_iff_ne.mp sgn.2)
    exact ⟨i,j,hv ▸ signPack_twist hperm (by rw [← heq]; exact hi) (by rw [← heq]; exact hj)⟩
  obtain ⟨r,perm,eq⟩ := mk m hm
  have wB : m.1 ∈ B := List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨hm,both⟩,rfl⟩)
  have tw := signPack_twist perm (i:=i) (j:=j) (by rw [← eq]; exact hi) (by rw [← eq]; exact hj)
  apply no_markedBad hg k h (by rw [List.toFinset_card_of_nodup hn]; exact hc)
  refine ⟨B,m.1,i,j,wB,tw,marked,?_⟩
  intro v hv out
  obtain ⟨r,hm⟩ := pick_one (List.mem_toFinset.mp hv)
  have packed : signPack v (cuts r) ∈ marks := List.mem_map.mpr ⟨(v,r),hm.1,rfl⟩
  have notBoth : (!bothSigns (signPack v (cuts r))) = true := by
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hh
    exact out (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨packed,hh⟩,rfl⟩))
  exact ctx v (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨packed,notBoth⟩,rfl⟩)

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def priority : List W → ℕ
  | [] => 0
  | w :: _ => w.toNat

def inOrder (p : ℕ) (a b w : W) : Bool :=
  decide (p ≤ w.toNat) || (a.toNat == p || b.toNat == p)

def Prior (g : W) (k p : ℕ) (seen s : Finset W) : Prop := p = 0 ∨
  ∃ prev start a b z r, p = z.toNat ∧ seen = insert z prev ∧ s = insert z r ∧
    start ⊆ prev ∧ a ≠ b ∧ z ∈ basicOps a b ∧ z ∉ prev ∧
    start = insert a (insert b r) ∧
    ∀ y, safeNext basicOps g k prev start y → z.toNat ≤ y.toNat

theorem allowed_order {g : W} {k p : ℕ} {seen s : Finset W} {a b z : W}
    (hprior : Prior g (k + 1) p seen s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hz : z ∈ basicOps a b) (fresh : z ∉ seen) {kept : Finset W}
    (eq : s = insert a (insert b kept))
    (tail : safeLive basicOps g k (insert z seen) (insert z kept)) : inOrder p a b z = true := by
  rcases hprior with h0 | ⟨prev, start, aa, bb, prevOut, r, hp, hseen, hs, sub,
    hab', hop, hnew, hstart, minimal⟩
  · simp [inOrder, h0]
  subst p seen
  rw [hs] at ha hb eq
  by_cases ea : a = prevOut
  · simp [inOrder, ea]
  by_cases eb : b = prevOut
  · simp [inOrder, eb]
  have smaller := minimal z (safe_swap sub hab' hop hnew hstart
    ⟨a, ha, b, hb, hab, ea, eb, hz, fresh, kept, eq, tail⟩)
  simp [inOrder, smaller]

def tryOut (p : ℕ) (next : ℕ → List W → Bool) (a b w : W)
    (extra : ℕ) (kept : List W) : Bool :=
  !(w == a || w == b) && inOrder p a b w && next extra (w :: kept)

def dispatch (p extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && tryOut p next a b w extra (r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && tryOut p next a b w (extra - 1) (a :: r)) ||
                       ((v ||| sep b == -1) && tryOut p next a b w (extra - 1) (b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && tryOut p next a b w (extra - 2) (a :: b :: r))

def optimized : ℕ → ℕ → ℕ → List W → Bool
  | 0, _, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, p, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    ((if extra = 0 ∧ 3 < k + 1 then consistent ws else true) &&
      ((if extra = 1 then oneOK ws else true) &&
      (pairs ws).any (fun (a, b, r) => dispatch p extra (fun e l => optimized k (priority l) e l) a b r)))

theorem dispatch_complete {k p extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (fresh : z ∉ a :: b :: r) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ordered : inOrder p a b z = true) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch p extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have ha : (z == a) = false := by simp [show z ≠ a from fun h => fresh (by simp [h])]
  have hb : (z == b) = false := by simp [show z ≠ b from fun h => fresh (by simp [h])]
  simp only [tryOut, ha, hb, ordered, Bool.or_false, Bool.not_false, Bool.true_and]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (p extra : ℕ)
    (hn : ws.Nodup) (room : extra + ws.length = n + 1) {seen : Finset W} (sub : ws.toFinset ⊆ seen)
    (h : safeLive basicOps g n seen ws.toFinset) (hpast : Prior g n p seen ws.toFinset) :
    optimized n p extra ws = true := by
  induction n generalizing ws p extra seen with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases minimal_safe BitVec.toNat h with done | ⟨z, step, minimal⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · rcases step with ⟨a, ha, b, hb, hab, hz, hfresh, needed, hs, tail⟩
      have hout : z ∉ ws.toFinset := fun hm => hfresh (sub hm)
      have ordered := allowed_order hpast ha hb hab hz hfresh hs tail
      obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      let cont := fun e l => optimized k (priority l) e l
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b)
          (ho : inOrder p a b z = true) : dispatch p extra cont a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have eqKept : (z :: kept).toFinset = insert z needed := by simp [hfin]
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have sub' : (z :: kept).toFinset ⊆ insert z seen := by
          rw [eqKept]
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · simp
          · exact Finset.mem_insert_of_mem (sub (by simp [hset, hu]))
        have hs' : safeLive basicOps g k (insert z seen) (z :: kept).toFinset := eqKept.symm ▸ tail
        have hl := safe_ordinary sub' hs'
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have fresh : z ∉ a :: b :: r := by
          intro hmem
          apply hout
          exact List.mem_toFinset.mpr (perm.mem_iff.mpr hmem)
        apply dispatch_complete (k := k) (extra := extra) cont hop fresh hk (by omega) (by omega) (cuts_full hg hl) ho
        apply ih _ _ _ hnd (by simp; omega) sub' hs'
        exact .inr ⟨seen, ws.toFinset, _, _, z, needed, rfl, rfl, eqKept, sub,
          hab, hz, hfresh, hs, minimal⟩
      have hguard : (if extra = 0 ∧ 3 < k + 1 then consistent ws else true) = true := by
        split
        next hh => exact consistent_live hg (k + 1) ws hn (by omega) (safe_ordinary sub h)
        next => rfl
      have hguard1 : (if extra = 1 then oneOK ws else true) = true := by
        split
        next hh => exact oneOK_live hg (k + 1) ws hn (by omega) (safe_ordinary sub h)
        next => rfl
      simp only [optimized, hguard, hguard1, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz ordered⟩
      · have he : inOrder p b a z = inOrder p a b z := by simp [inOrder, Bool.or_comm]
        exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
          (ops_swap a b ▸ hz) (he.trans ordered)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n 0 (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := safe_compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hp : ws.toFinset ⊆ inputs.toFinset := eq.symm ▸ hs
  have hs' : safeLive basicOps g n inputs.toFinset ws.toFinset := eq.symm ▸ hl
  have hl' := safe_ordinary hp hs'
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws 0 _ hnd (by omega : n+1-ws.length+ws.length=n+1) hp hs' (.inl rfl)]⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 160 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 160)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 160) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 160) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 160) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#160)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

abbrev Z := ℕ × ℕ

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def bor (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def band (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x
def bnot (x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false x
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem bor_eq (x y : Bool) : bor x y = (x || y) := by cases x <;> rfl
theorem band_eq (x y : Bool) : band x y = (x && y) := by cases x <;> rfl
theorem bnot_eq (x : Bool) : bnot x = !x := by cases x <;> rfl

def sepN (P x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 80) x) P
def enc (w : W) : Z := (w.toNat, (sep w).toNat)
def cutsZ (zs : List Z) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun z _ ih => Nat.lor z.2 ih) zs
def isGoalZ (G M : ℕ) (zs : List Z) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z t _ => List.rec (motive := fun _ => Bool) (bor (Nat.beq z.1 G) (Nat.beq z.1 M)) (fun _ _ _ => false) t) zs
def revApp (pre t : List Z) : List Z :=
  List.rec (motive := fun _ => List Z → List Z) (fun acc => acc) (fun x _ ih acc => ih (x :: acc)) pre t
def stL (l : List Z) (k : List Z → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k []) (fun x t _ => k (x :: t)) l
def forceL (l : List Z) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun z _ ih k => st z.1 fun a => st z.2 fun b => ih (fun r => k ((a, b) :: r))) l
abbrev Z3 := Z × ℕ
def stripK (t : List Z3) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun p _ ih k => Prod.rec (motive := fun _ => Bool) (fun z _ => ih (fun r => k (z :: r))) p) t
def mkR (pre : List Z) (t : List Z3) (k : List Z → Bool) : Bool :=
  stripK t fun s => stL (revApp pre s) k
def sufFin (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c c' : ℕ) : Bool := k ((z, c) :: ts) c'
def sufStep (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c : ℕ) : Bool := st (Nat.lor z.2 c) (sufFin k z ts c)
def sufK (zs : List Z) : (List Z3 → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z3 → ℕ → Bool) → Bool) (fun k => k [] 0) (fun z _ ih k => ih (sufStep k z)) zs
def stepB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (zb : Z) (suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (zb :: pre) (Nat.lor zb.2 cp)) true (f zb pre t (Nat.lor cp suf))
def loopB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun b t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepB f t ih pre cp) b) t pre cp
def stepA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (za : Z) (_suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (za :: pre) (Nat.lor za.2 cp)) true (loopB (f za) t pre cp)
def loopA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (ws : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun a t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepA f t ih pre cp) a) ws pre cp
def priorityZ : List Z → ℕ
  | [] => 0
  | w :: _ => w.1

def orderZ (p : ℕ) (a b : Z) (w : ℕ) : Bool :=
  bor (Nat.ble p w) (bor (Nat.beq a.1 p) (Nat.beq b.1 p))

def tryOutZ (p : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (w sw e : ℕ) (kept : List Z) : Bool :=
  Bool.rec (motive := fun _ => Bool) (band (orderZ p a b w) (next e ((w, sw) :: kept))) false (bor (Nat.beq w a.1) (Nat.beq w b.1))

def tryZ (P M p extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (tryOutZ p next a b w sw extra (r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (tryOutZ p next a b w sw e (a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (tryOutZ p next a b w sw e (b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => tryOutZ p next a b w sw e (a :: b :: r)))))
def tryR (P M p extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (mkR pre t fun r => tryOutZ p next a b w sw extra (r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (mkR pre t fun r => tryOutZ p next a b w sw e (a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (mkR pre t fun r => tryOutZ p next a b w sw e (b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => mkR pre t fun r => tryOutZ p next a b w sw e (a :: b :: r)))))
def dispB (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryZ P M p extra next base a b r))
    (bor (st (Nat.lor a.1 b.1) (tryZ P M p extra next base a b r))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryZ P M p extra next base a b r))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryZ P M p extra next base a b r))))
def dispR (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryR P M p extra next base a b pre t))
    (bor (st (Nat.lor a.1 b.1) (tryR P M p extra next base a b pre t))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryR P M p extra next base a b pre t))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryR P M p extra next base a b pre t))))
def dispH (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  Bool.rec (motive := fun _ => Bool) (dispR P M F p extra next a b base pre t)
    (mkR pre t fun r => dispB P M F p extra next base a b r) (Nat.ble 2 extra)
def dispZ (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (r : List Z) : Bool :=
  st (cutsZ r) fun base => dispB P M F p extra next base a b r
def dispHf (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  dispH P M F p extra next a b base pre t
def try0d (p : ℕ) (nx : List Z → Bool) (a b : Z) (w sw : ℕ) (r : List Z) : Bool := tryOutZ p (fun _ => nx) a b w sw 0 r
def try0e (p : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (w sw : ℕ) : Bool := mkR pre t (try0d p nx a b w sw)
def try0c (P p : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) (try0e p nx a b pre t w)
def disp0 (P M F p : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land b.1 (Nat.sub F a.1)) (try0c P p nx a b pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land b.1 (Nat.sub F a.1))) base) M))
        true
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 (Nat.sub F b.1)) (try0c P p nx a b pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land a.1 (Nat.sub F b.1))) base) M)))
      true
      (Bool.rec (motive := fun _ => Bool) false (st (Nat.lor a.1 b.1) (try0c P p nx a b pre t))
        (Nat.beq (Nat.lor (sepN P (Nat.lor a.1 b.1)) base) M)))
    true
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 b.1) (try0c P p nx a b pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.land a.1 b.1)) base) M))
def fastK (P M F p : ℕ) (nx : List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool := loopA (disp0 P M F p nx) ts [] 0
def genK (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool :=
  loopA (dispHf P M F p extra next) ts [] 0
def agreeZ (M : ℕ) (w : Z) (other : ℕ) : Bool :=
  st (Nat.land w.2 (Nat.sub M other)) fun unique =>
    st (Nat.land unique w.1) fun chosen => bor (Nat.beq chosen 0) (Nat.beq chosen unique)

def agreeLoop (M : ℕ) (ts : List Z3) (pre : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun (w, rest) _ ih cp => band (agreeZ M w (Nat.lor cp rest))
      (st (Nat.lor cp w.2) ih)) ts pre

def consistentZ (M : ℕ) (zs : List Z) : Bool := sufK zs (fun ts _ => agreeLoop M ts 0)

def zeroK (P M F j p : ℕ) (nx : List Z → Bool) (ts : List Z3) (c : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (band (agreeLoop M ts 0) (fastK P M F p nx ts c))
    (fastK P M F p nx ts c) (Nat.ble j 2)

def oneOKZ (zs : List Z) : Bool :=
  oneOK (zs.map fun z => BitVec.ofNat 160 z.1)

def extraGuardZ (extra : ℕ) (zs : List Z) : Bool :=
  Bool.rec (motive := fun _ => Bool) true (oneOKZ zs) (Nat.beq extra 1)

theorem extraGuardZ_eq (e : ℕ) (zs : List Z) :
    extraGuardZ e zs = if e = 1 then oneOKZ zs else true := by
  unfold extraGuardZ
  by_cases h : e = 1
  · subst e; rfl
  · have no : Nat.beq e 1 = false := by
      cases hh : Nat.beq e 1
      · rfl
      · exact (h (Nat.eq_of_beq_eq_true hh)).elim
    simp [no,h]

def optimizedZ (P M F G k : ℕ) : ℕ → ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List Z → Bool) (fun _ _ zs => isGoalZ G M zs)
    (fun j ih p extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (band (extraGuardZ extra zs) (sufK zs (genK P M F p extra (fun e l => ih (priorityZ l) e l))))
        (sufK zs (zeroK P M F j p (fun l => ih (priorityZ l) 0 l)))
        (Nat.beq extra 0))
      true (isGoalZ G M zs)) k
def zipK (P : ℕ) (ws : List ℕ) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w fun w' => st (sepN P w') fun s => ih (fun r => k ((w', s) :: r))) ws
def searchZ (n : ℕ) (inputs : List ℕ) : Bool :=
  st (Nat.pow 2 80) fun P => st (Nat.sub P 1) fun M => st (Nat.sub (Nat.pow 2 160) 1) fun F => st (Nat.mul M P) fun G =>
    zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedZ P M F G n 0 e s)

theorem revApp_eq (pre t : List Z) : revApp pre t = pre.reverse ++ t := by
  induction pre generalizing t with
  | nil => rfl
  | cons x pre ih => show revApp pre (x :: t) = _; rw [ih]; simp

theorem stL_eq (l : List Z) (k : List Z → Bool) : stL l k = k l := by
  cases l <;> rfl

theorem forceL_eq (l : List Z) (k : List Z → Bool) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons z t ih =>
    show st z.1 (fun a => st z.2 fun b => forceL t (fun r => k ((a, b) :: r))) = _
    rw [st_eq, st_eq, ih]

def triples : List Z → List Z3
  | [] => []
  | z :: t => (z, cutsZ t) :: triples t

theorem strip_triples (t : List Z) : (triples t).map Prod.fst = t := by
  induction t with
  | nil => rfl
  | cons z t ih => simp [triples, ih]

theorem stripK_eq (t : List Z3) (k : List Z → Bool) : stripK t k = k (t.map Prod.fst) := by
  induction t generalizing k with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨z, c⟩ := p
    show stripK t (fun r => k (z :: r)) = _
    rw [ih]; rfl

theorem mkR_eq (pre : List Z) (t : List Z3) (k : List Z → Bool) :
    mkR pre t k = k (pre.reverse ++ t.map Prod.fst) := by
  unfold mkR
  rw [stripK_eq, stL_eq, revApp_eq]

theorem rec_or (x y : Bool) : Bool.rec (motive := fun _ => Bool) y true x = (x || y) := by cases x <;> rfl
theorem rec_and (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by cases x <;> rfl

theorem sufK_eq (zs : List Z) (k : List Z3 → ℕ → Bool) : sufK zs k = k (triples zs) (cutsZ zs) := by
  induction zs generalizing k with
  | nil => rfl
  | cons z t ih =>
    show sufK t (sufStep k z) = _
    rw [ih]; rfl

theorem cutsZ_append (x y : List Z) : cutsZ (x ++ y) = Nat.lor (cutsZ x) (cutsZ y) := by
  induction x with
  | nil => show cutsZ y = Nat.lor 0 (cutsZ y); simp
  | cons z t ih =>
    show Nat.lor z.2 (cutsZ (t ++ y)) = Nat.lor (Nat.lor z.2 (cutsZ t)) (cutsZ y)
    rw [ih]; exact (Nat.lor_assoc _ _ _).symm

theorem cutsZ_reverse (x : List Z) : cutsZ x.reverse = cutsZ x := by
  induction x with
  | nil => rfl
  | cons z t ih =>
    rw [List.reverse_cons, cutsZ_append, ih]
    show Nat.lor (cutsZ t) (Nat.lor z.2 0) = Nat.lor z.2 (cutsZ t)
    rw [show Nat.lor z.2 0 = z.2 from Nat.or_zero _]; exact Nat.lor_comm _ _

theorem loopB_eq (f : Z → List Z → List Z3 → ℕ → Bool) (g : Z → ℕ → List Z → Bool)
    (hf : ∀ b pre t base, f b pre t base = g b base (pre.reverse ++ t.map Prod.fst)) (t pre : List Z) :
    loopB f (triples t) pre (cutsZ pre) =
      (singles t).any (fun p => g p.1 (cutsZ (pre.reverse ++ p.2)) (pre.reverse ++ p.2)) := by
  induction t generalizing pre with
  | nil => rfl
  | cons b t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopB f (triples t) (b :: pre) (Nat.lor b.2 (cutsZ pre))) true
      (f b pre (triples t) (Nat.lor (cutsZ pre) (cutsZ t))) = _
    rw [rec_or, hf, strip_triples, show Nat.lor b.2 (cutsZ pre) = cutsZ (b :: pre) from rfl, ih,
      ← cutsZ_reverse pre, ← cutsZ_append]
    simp [singles, List.any_map, Function.comp_def]

theorem loopA_eq (f : Z → Z → List Z → List Z3 → ℕ → Bool) (g : Z → Z → ℕ → List Z → Bool)
    (hf : ∀ a b pre t base, f a b pre t base = g a b base (pre.reverse ++ t.map Prod.fst)) (ws pre : List Z) :
    loopA f (triples ws) pre (cutsZ pre) =
      (pairs ws).any (fun p => g p.1 p.2.1 (cutsZ (pre.reverse ++ p.2.2)) (pre.reverse ++ p.2.2)) := by
  induction ws generalizing pre with
  | nil => rfl
  | cons a t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopA f (triples t) (a :: pre) (Nat.lor a.2 (cutsZ pre))) true
      (loopB (f a) (triples t) pre (cutsZ pre)) = _
    rw [rec_or, loopB_eq (f a) (g a) (hf a), show Nat.lor a.2 (cutsZ pre) = cutsZ (a :: pre) from rfl, ih]
    simp [pairs, List.any_map, List.any_append, Function.comp_def]

theorem tryR_eq (P M p extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) :
    tryR P M p extra next base a b pre t w = tryZ P M p extra next base a b (pre.reverse ++ t.map Prod.fst) w := by
  unfold tryR tryZ
  simp only [mkR_eq]

theorem dispR_eq (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispR P M F p extra next a b base pre t = dispB P M F p extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispR dispB
  simp only [st_eq, tryR_eq]

theorem dispH_eq (P M F p extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispH P M F p extra next a b base pre t = dispB P M F p extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispH
  cases Nat.ble 2 extra with
  | false => exact dispR_eq P M F p extra next a b base pre t
  | true => exact mkR_eq pre t _

theorem tryZ_zero (P M p : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) :
    tryZ P M p 0 next base a b r w = (Nat.beq (Nat.lor (sepN P w) base) M && tryOutZ p next a b w (sepN P w) 0 r) := by
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  simp [show Nat.ble 2 0 = false from rfl]

theorem disp0_eq (P M F p : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) :
    disp0 P M F p (next 0) a b pre t base = dispB P M F p 0 next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold disp0 dispB try0c try0e try0d
  simp only [st_eq, rec_or, rec_and, bor_eq, mkR_eq, tryZ_zero, tryOutZ]

theorem agreeLoop_eq (M : ℕ) (zs pre : List Z) :
    agreeLoop M (triples zs) (cutsZ pre) = (singles zs).all (fun p =>
      agreeZ M p.1 (cutsZ (pre.reverse ++ p.2))) := by
  induction zs generalizing pre with
  | nil => rfl
  | cons w t ih =>
    show band (agreeZ M w (Nat.lor (cutsZ pre) (cutsZ t)))
      (st (Nat.lor (cutsZ pre) w.2) (agreeLoop M (triples t))) = _
    have comm : Nat.lor (cutsZ pre) w.2 = Nat.lor w.2 (cutsZ pre) := Nat.lor_comm _ _
    rw [band_eq, st_eq, comm,
      show Nat.lor w.2 (cutsZ pre) = cutsZ (w :: pre) from rfl, ih,
      ← cutsZ_reverse pre, ← cutsZ_append]
    simp [singles, List.all_map, Function.comp_def]

theorem optimizedZ_succ (P M F G k p extra : ℕ) (zs : List Z) :
    optimizedZ P M F G (k + 1) p extra zs =
      (isGoalZ G M zs || ((if extra = 0 ∧ 3 < k + 1 then consistentZ M zs else true) &&
        ((if extra = 1 then oneOKZ zs else true) &&
        (pairs zs).any (fun q => dispZ P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l) q.1 q.2.1 q.2.2)))) := by
  show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (band (extraGuardZ extra zs) (sufK zs (genK P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l))))
        (sufK zs (zeroK P M F k p (fun l => optimizedZ P M F G k (priorityZ l) 0 l))) (Nat.beq extra 0))
      true (isGoalZ G M zs) = _
  rw [rec_or]
  congr 1
  cases he : Nat.beq extra 0 with
  | true =>
    have e0 : extra = 0 := Nat.eq_of_beq_eq_true he
    subst e0
    show sufK zs (zeroK P M F k p (fun l => optimizedZ P M F G k (priorityZ l) 0 l)) = _
    have h := loopA_eq (disp0 P M F p (fun l => optimizedZ P M F G k (priorityZ l) 0 l))
      (fun a b base r => dispB P M F p 0 (fun e l => optimizedZ P M F G k (priorityZ l) e l) base a b r)
      (fun a b pre t base => disp0_eq P M F p (fun e l => optimizedZ P M F G k (priorityZ l) e l) a b pre t base) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    unfold zeroK fastK consistentZ
    simp only [sufK_eq, h, dispZ, st_eq, true_and]
    cases hh : Nat.ble k 2 with
    | false =>
      have hlarge : 3 < k + 1 := by
        by_contra! hsmall
        have yes : Nat.ble k 2 = true := by simp [Nat.ble_eq, show k ≤ 2 by omega]
        simp [yes] at hh
      simp [hlarge, band_eq]
    | true =>
      have hsmall : ¬3 < k + 1 := by have := Nat.le_of_ble_eq_true hh; omega
      simp [hsmall]
  | false =>
    have e0 : extra ≠ 0 := by intro eq; simp [eq] at he
    show band (extraGuardZ extra zs) (sufK zs (genK P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l))) = _
    rw [band_eq, extraGuardZ_eq, sufK_eq]
    have h := loopA_eq (dispHf P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l))
      (fun a b base r => dispB P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l) base a b r)
      (fun a b pre t base => dispH_eq P M F p extra _ a b base pre t) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show ((if extra = 1 then oneOKZ zs else true) && loopA (dispHf P M F p extra (fun e l => optimizedZ P M F G k (priorityZ l) e l)) (triples zs) [] 0) = _
    rw [h]
    simp [dispZ, st_eq, e0]

theorem singles_map {α β : Type} (g : α → β) (l : List α) :
    singles (l.map g) = (singles l).map (fun p => (g p.1, p.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [singles, ih, Function.comp_def]

theorem pairs_map {α β : Type} (g : α → β) (l : List α) :
    pairs (l.map g) = (pairs l).map (fun p => (g p.1, g p.2.1, p.2.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pairs, ih, singles_map, Function.comp_def]

theorem sepN_enc (w : W) : sepN (2 ^ 80) w.toNat = (sep w).toNat := by
  show ((w.toNat >>> 80) ^^^ w.toNat) % 2 ^ 80 = _
  rw [Nat.xor_mod_two_pow]
  simp [sep]

theorem cutsZ_enc (ws : List W) : cutsZ (ws.map enc) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    show Nat.lor (sep w).toNat (cutsZ (t.map enc)) = _
    rw [ih]; simp [cuts]

theorem agreeZ_enc (w : W) (r : List W) :
    agreeZ (2 ^ 80 - 1) (enc w) (cutsZ (r.map enc)) = agree w (cuts r) := by
  have hc := cutsZ_enc r
  have hn : Nat.sub (2 ^ 80 - 1) (cuts r).toNat = (~~~cuts r).toNat := by simp
  rw [hc]
  unfold agreeZ agree
  simp only [st_eq, bor_eq, enc, hn]
  have hu : Nat.land (sep w).toNat (~~~cuts r).toNat = (sep w &&& ~~~cuts r).toNat := by simp
  rw [hu]
  have he (u : BitVec 80) : Nat.land u.toNat w.toNat = (u &&& w.setWidth 80).toNat := by
    have hm : (u.toNat &&& w.toNat) % 2 ^ 80 = (u.toNat % 2 ^ 80) &&& (w.toNat % 2 ^ 80) :=
      Nat.and_mod_two_pow
    simp only [Nat.mod_eq_of_lt u.isLt, BitVec.toNat_and, BitVec.toNat_setWidth] at hm ⊢
    rw [← hm]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.and_le_left ..) u.isLt)).symm
  rw [he]
  have cmp (a b : BitVec 80) : Nat.beq a.toNat b.toNat = (a == b) := by
    rw [Bool.eq_iff_iff]
    simp [← BitVec.toNat_inj]
  rw [show (0 : ℕ) = (0 : BitVec 80).toNat from rfl, cmp, cmp]

theorem consistentZ_enc (ws : List W) : consistentZ (2 ^ 80 - 1) (ws.map enc) = consistent ws := by
  unfold consistentZ consistent
  rw [sufK_eq, show (0 : ℕ) = cutsZ [] from rfl, agreeLoop_eq]
  simp only [singles_map, List.all_map, Function.comp_def, List.reverse_nil, List.nil_append]
  apply congrArg (fun f => List.all (singles ws) f)
  funext p
  rcases p with ⟨a, r⟩
  exact agreeZ_enc a r

theorem beq_full (x : BitVec 80) : Nat.beq x.toNat (2 ^ 80 - 1) = (x == -1) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem beq_word (x y : W) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem isGoalZ_enc (ws : List W) :
    isGoalZ goal.toNat (~~~goal).toNat (ws.map enc) = (ws == [goal] || ws == [~~~goal]) := by
  cases ws with
  | nil => rfl
  | cons w t =>
    cases t with
    | nil =>
      show bor (Nat.beq w.toNat goal.toNat) (Nat.beq w.toNat (~~~goal).toNat) = _
      rw [bor_eq, beq_word, beq_word]; simp
    | cons u t => simp [isGoalZ]

theorem sameZ_enc (w a : W) : Nat.beq w.toNat (enc a).1 = (w == a) := by
  apply Bool.eq_iff_iff.mpr
  simp [enc, BitVec.toNat_inj]

theorem orderZ_enc (p : ℕ) (a b w : W) :
    orderZ p (enc a) (enc b) w.toNat = inOrder p a b w := by
  have le : Nat.ble p w.toNat = decide (p ≤ w.toNat) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact Iff.of_eq Nat.ble_eq
  unfold orderZ inOrder enc
  simp only [bor_eq, le]
  rfl

theorem tryZ_enc (p extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b w : W) (r : List W) :
    tryZ (2 ^ 80) (2 ^ 80 - 1) p extra nextN (cuts r).toNat (enc a) (enc b) (r.map enc) w.toNat =
      (((sep w ||| cuts r == -1) && tryOut p next a b w extra (r)) ||
      ((extra != 0) && (((sep w ||| cuts r ||| sep a == -1) && tryOut p next a b w (extra - 1) (a :: r)) ||
                         ((sep w ||| cuts r ||| sep b == -1) && tryOut p next a b w (extra - 1) (b :: r)))) ||
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1) && tryOut p next a b w (extra - 2) (a :: b :: r))) := by
  have e1 : ((w.toNat, (sep w).toNat) :: r.map enc) = (w :: r).map enc := rfl
  have e2 : ((w.toNat, (sep w).toNat) :: enc a :: r.map enc) = (w :: a :: r).map enc := rfl
  have e3 : ((w.toNat, (sep w).toNat) :: enc b :: r.map enc) = (w :: b :: r).map enc := rfl
  have e4 : ((w.toNat, (sep w).toNat) :: enc a :: enc b :: r.map enc) = (w :: a :: b :: r).map enc := rfl
  have o1 : Nat.lor (sep w).toNat (cuts r).toNat = (sep w ||| cuts r).toNat := by simp
  have o2 : Nat.lor (sep w ||| cuts r).toNat (enc a).2 = (sep w ||| cuts r ||| sep a).toNat := by simp [enc]
  have o3 : Nat.lor (sep w ||| cuts r).toNat (enc b).2 = (sep w ||| cuts r ||| sep b).toNat := by simp [enc]
  have o4 : Nat.lor (sep w ||| cuts r ||| sep a).toNat (enc b).2 = (sep w ||| cuts r ||| sep a ||| sep b).toNat := by simp [enc]
  unfold tryZ tryOutZ tryOut
  simp only [st_eq, bor_eq, band_eq, bnot_eq, sameZ_enc, orderZ_enc]
  have red (x y : Bool) : Bool.rec (motive := fun _ => Bool) x false y = (!y && x) := by cases y <;> rfl
  simp only [red]
  rw [sepN_enc, o1, o2, o3, o4, e1, e2, e3, e4, hn, hn, hn, hn, beq_full, beq_full, beq_full, beq_full]
  have hb : ∀ m : ℕ, Nat.beq (m + 1) 0 = false := fun _ => rfl
  have hl1 : Nat.ble 2 1 = false := rfl
  have hl2 : ∀ m : ℕ, Nat.ble 2 (m + 1 + 1) = true := fun m => by simp [Nat.ble_eq]
  cases extra with
  | zero => simp [Bool.and_assoc, show Nat.ble 2 0 = false from rfl]
  | succ m => cases m <;> simp [hb, hl1, hl2, Bool.or_assoc, Bool.and_assoc]

theorem dispZ_enc (p extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b : W) (r : List W) :
    dispZ (2 ^ 80) (2 ^ 80 - 1) (2 ^ 160 - 1) p extra nextN (enc a) (enc b) (r.map enc) = dispatch p extra next a b r := by
  have a1 : Nat.land (enc a).1 (enc b).1 = (a &&& b).toNat := by simp [enc]
  have a2 : Nat.lor (enc a).1 (enc b).1 = (a ||| b).toNat := by simp [enc]
  have a3 : Nat.land (enc a).1 (Nat.sub (2 ^ 160 - 1) (enc b).1) = (a &&& ~~~b).toNat := by simp [enc]
  have a4 : Nat.land (enc b).1 (Nat.sub (2 ^ 160 - 1) (enc a).1) = (b &&& ~~~a).toNat := by simp [enc]
  unfold dispZ dispB
  simp only [st_eq, bor_eq]
  rw [cutsZ_enc, a1, a2, a3, a4, tryZ_enc p extra nextN next hn, tryZ_enc p extra nextN next hn,
    tryZ_enc p extra nextN next hn, tryZ_enc p extra nextN next hn]
  simp [dispatch, ops, Bool.or_assoc, BitVec.or_comm]

theorem priorityZ_enc (ws : List W) : priorityZ (ws.map enc) = priority ws := by
  cases ws <;> rfl

theorem oneOKZ_enc (ws : List W) : oneOKZ (ws.map enc) = oneOK ws := by
  unfold oneOKZ
  congr 1
  rw [List.map_map]
  simp [Function.comp_def, enc]

theorem optimizedZ_enc (k : ℕ) : ∀ (p extra : ℕ) (ws : List W),
    optimizedZ (2 ^ 80) (2 ^ 80 - 1) (2 ^ 160 - 1) goal.toNat k p extra (ws.map enc) = optimized k p extra ws := by
  have gm : (2 ^ 80 - 1 : ℕ) = (~~~goal).toNat := by decide +kernel
  induction k with
  | zero =>
    intro p extra ws
    show isGoalZ goal.toNat (2 ^ 80 - 1) (ws.map enc) = _
    rw [gm, isGoalZ_enc]; simp [optimized]
  | succ k ih =>
    intro p extra ws
    rw [optimizedZ_succ, gm, isGoalZ_enc, pairs_map, List.any_map, ← gm]
    simp only [optimized, consistentZ_enc, oneOKZ_enc]
    congr 1
    congr 1
    congr 1
    apply congrArg (fun f => List.any (pairs ws) f)
    funext entry
    obtain ⟨a, b, r⟩ := entry
    let nextN := fun e l => optimizedZ (2 ^ 80) (2 ^ 80 - 1) (2 ^ 160 - 1) goal.toNat k (priorityZ l) e l
    let next := fun e l => optimized k (priority l) e l
    have hcon : ∀ e l, nextN e (l.map enc) = next e l := by
      intro e l
      show optimizedZ (2 ^ 80) (2 ^ 80 - 1) (2 ^ 160 - 1) goal.toNat k (priorityZ (l.map enc)) e (l.map enc) =
        optimized k (priority l) e l
      rw [priorityZ_enc]
      exact ih (priority l) e l
    simpa [nextN, next] using dispZ_enc p extra nextN next hcon a b r

theorem zipK_eq (P : ℕ) (ws : List ℕ) (k : List Z → Bool) :
    zipK P ws k = k (ws.map fun w => (w, sepN P w)) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w t ih =>
    show st w (fun w' => st (sepN P w') fun s => zipK P t (fun r => k ((w', s) :: r))) = _
    rw [st_eq, st_eq, ih]; rfl

theorem searchZ_enc (n : ℕ) (inputs : List W) : searchZ n (inputs.map BitVec.toNat) = search n inputs := by
  have gm : (Nat.mul (Nat.sub (Nat.pow 2 80) 1) (Nat.pow 2 80)) = goal.toNat := by decide +kernel
  have hz : ((inputs.map BitVec.toNat).map fun w => (w, sepN (2 ^ 80) w)) = inputs.map enc := by
    rw [List.map_map]; apply List.map_congr_left; intro w _
    show (w.toNat, sepN (2 ^ 80) w.toNat) = enc w
    rw [sepN_enc]; rfl
  unfold searchZ search
  simp only [st_eq]
  rw [zipK_eq, gm]
  show ((List.map (fun w => (w, sepN (2 ^ 80) w)) (List.map BitVec.toNat inputs)).sublists.any _) = _
  rw [hz, List.sublists_map, List.any_map]
  apply congrArg (fun f => List.any inputs.sublists f)
  funext s
  simp only [Function.comp, forceL_eq, List.length_map, cutsZ_enc]
  rw [show Nat.sub (Nat.pow 2 80) 1 = 2 ^ 80 - 1 from rfl, show Nat.sub (Nat.pow 2 160) 1 = 2 ^ 160 - 1 from rfl,
    show Nat.pow 2 80 = 2 ^ 80 from rfl, beq_full, optimizedZ_enc, Bool.and_assoc]

theorem search_of_fast (n : ℕ) (inputs : List W) (h : searchZ n (inputs.map BitVec.toNat) = false) :
    search n inputs = false := by
  rw [← searchZ_enc]; exact h

def cP : ℕ := Nat.pow 2 80
def cM : ℕ := Nat.sub cP 1
def cF : ℕ := Nat.sub (Nat.pow 2 160) 1
def cG : ℕ := Nat.mul cM cP

def eqL (x y : List Z) : Bool :=
  List.rec (motive := fun _ => List Z → Bool)
    (fun y => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) y)
    (fun a _ ih y => List.rec (motive := fun _ => Bool) false
      (fun b t _ => band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (ih t))) y) x y
def lookup (e : ℕ) (zs : List Z) (memo : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (band (Nat.beq m.1 e) (eqL m.2 zs)) ih) memo
def optimizedM (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut k : ℕ) : ℕ → ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List Z → Bool) (fun _ _ zs => isGoalZ G M zs)
    (fun j ih p extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (band (extraGuardZ extra zs) (sufK zs (genK P M F p extra (fun e l => ih (priorityZ l) e l))))
          (sufK zs (zeroK P M F j p (fun l => ih (priorityZ l) 0 l)))
          (Nat.beq extra 0))
        true (isGoalZ G M zs))
      false (band (Nat.beq j cut) (band (Nat.beq p (priorityZ zs)) (lookup extra zs memo)))) k
def zipMemo (P : ℕ) (mw : List (ℕ × List ℕ)) : (List (ℕ × List Z) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × List Z) → Bool) → Bool) (fun k => k [])
    (fun m _ ih k => st m.1 fun e => zipK P m.2 fun zs => ih (fun r => k ((e, zs) :: r))) mw
def anyRec (f : ℕ × List Z → Bool) (l : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (f m) ih) l
def runG (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ)) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipMemo P group fun grp =>
      anyRec (fun m => optimizedM P M F G memo cut k (priorityZ m.2) m.1 m.2) grp
def runS (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedM P M F G memo cut n 0 e s)
def zl (ws : List ℕ) : List Z := ws.map fun w => (w, sepN cP w)
def Dead (k e : ℕ) (ws : List ℕ) : Prop := optimizedZ cP cM cF cG k (priorityZ (zl ws)) e (zl ws) = false

theorem eqL_eq : ∀ (x y : List Z), eqL x y = true → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b t => exact absurd (show false = true from h) (by decide)
  | cons a s ih =>
    intro y h
    cases y with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b t =>
      have h' : band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (eqL s t)) = true := h
      rw [band_eq, band_eq] at h'
      simp only [Bool.and_eq_true] at h'
      obtain ⟨h1, h2, h3⟩ := h'
      rw [ih t h3, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)]

theorem lookup_mem (e : ℕ) (zs : List Z) : ∀ memo : List (ℕ × List Z), lookup e zs memo = true → (e, zs) ∈ memo := by
  intro memo
  induction memo with
  | nil => intro h; exact absurd (show false = true from h) (by decide)
  | cons m t ih =>
    intro h
    have h' : bor (band (Nat.beq m.1 e) (eqL m.2 zs)) (lookup e zs t) = true := h
    rw [bor_eq, band_eq] at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with ⟨h1, h2⟩ | h3
    · have hme : m = (e, zs) := Prod.ext (Nat.eq_of_beq_eq_true h1) (eqL_eq _ _ h2)
      rw [hme]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h3)

theorem optimizedM_eq (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut : ℕ)
    (hm : ∀ m ∈ memo, optimizedZ P M F G (cut + 1) (priorityZ m.2) m.1 m.2 = false) :
    ∀ (k p e : ℕ) (zs : List Z), optimizedM P M F G memo cut k p e zs = optimizedZ P M F G k p e zs := by
  intro k
  induction k with
  | zero => intro p e zs; rfl
  | succ j ih =>
    intro p e zs
    have hfun : optimizedM P M F G memo cut j = optimizedZ P M F G j :=
      funext fun pp => funext fun ee => funext fun ls => ih pp ee ls
    show Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (band (extraGuardZ e zs) (sufK zs (genK P M F p e (fun ee ls => optimizedM P M F G memo cut j (priorityZ ls) ee ls))))
            (sufK zs (zeroK P M F j p (fun ls => optimizedM P M F G memo cut j (priorityZ ls) 0 ls)))
            (Nat.beq e 0))
          true (isGoalZ G M zs))
        false (band (Nat.beq j cut) (band (Nat.beq p (priorityZ zs)) (lookup e zs memo))) =
          optimizedZ P M F G (j + 1) p e zs
    rw [hfun]
    cases hc : band (Nat.beq j cut) (band (Nat.beq p (priorityZ zs)) (lookup e zs memo)) with
    | false => rfl
    | true =>
      rw [band_eq, band_eq] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hj, hp, hmem⟩ := hc
      have hj' := Nat.eq_of_beq_eq_true hj
      have hp' := Nat.eq_of_beq_eq_true hp
      have hd := hm _ (lookup_mem e zs memo hmem)
      subst j p
      exact hd.symm

theorem zipMemo_eq (P : ℕ) (mw : List (ℕ × List ℕ)) (k : List (ℕ × List Z) → Bool) :
    zipMemo P mw k = k (mw.map fun m => (m.1, m.2.map fun w => (w, sepN P w))) := by
  induction mw generalizing k with
  | nil => rfl
  | cons m t ih =>
    show st m.1 (fun e => zipK P m.2 fun zs => zipMemo P t (fun r => k ((e, zs) :: r))) = _
    rw [st_eq, zipK_eq, ih]; rfl

theorem anyRec_false (f : ℕ × List Z → Bool) : ∀ l : List (ℕ × List Z), anyRec f l = false → ∀ m ∈ l, f m = false := by
  intro l
  induction l with
  | nil => intro _ m hm; cases hm
  | cons a t ih =>
    intro h m hm
    have h' : bor (f a) (anyRec f t) = false := h
    rw [bor_eq] at h'
    simp only [Bool.or_eq_false_iff] at h'
    rcases List.mem_cons.mp hm with rfl | ht
    · exact h'.1
    · exact ih h'.2 m ht

theorem memo_dead (mw : List (ℕ × List ℕ)) (k : ℕ) (hm : ∀ m ∈ mw, Dead k m.1 m.2) :
    ∀ x ∈ (mw.map fun m => (m.1, m.2.map fun w => (w, sepN cP w))), optimizedZ cP cM cF cG k (priorityZ x.2) x.1 x.2 = false := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hm y hy

theorem dead_group (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ))
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runG mw cut k group = false) : ∀ m ∈ group, Dead k m.1 m.2 := by
  unfold runG at h
  simp only [st_eq, zipMemo_eq] at h
  intro m hmem
  have hd := anyRec_false _ _ h (m.1, m.2.map fun w => (w, sepN cP w)) (List.mem_map.mpr ⟨m, hmem, rfl⟩)
  rw [optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at hd
  exact hd

theorem searchZ_c (n : ℕ) (inputs : List ℕ) : searchZ n inputs = ((zl inputs).sublists.any fun s =>
    decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) cM && optimizedZ cP cM cF cG n 0 (n + 1 - s.length) s)) := by
  unfold searchZ
  simp only [st_eq, zipK_eq, forceL_eq]
  rfl

theorem search_of_run (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ)
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runS mw cut n inputs = false) : searchZ n inputs = false := by
  rw [searchZ_c]
  unfold runS at h
  simp only [st_eq, zipMemo_eq, zipK_eq, forceL_eq, optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at h
  exact h

theorem all_nil {p : ℕ × List ℕ → Prop} : ∀ m ∈ ([] : List (ℕ × List ℕ)), p m := by
  intro m hm; cases hm

theorem all_append {p : ℕ × List ℕ → Prop} {l1 l2 : List (ℕ × List ℕ)} (h1 : ∀ m ∈ l1, p m) (h2 : ∀ m ∈ l2, p m) :
    ∀ m ∈ l1 ++ l2, p m := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 m h
  · exact h2 m h

def tbl : ℕ := 430717921945890730

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit tbl (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 9 inputs = false)
    (sample : ∀ k : Fin 160,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    9 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 160) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 9 inputs nd (lift low run)))

def rows : List W := [
  (0x4240070e0306c882834#80 ++ 0x6dd7c465e0344caafa65#80 : BitVec 160),
  (0x981bf3308af46199b9eb#80 ++ 0x49a2f3108ae46199b96b#80 : BitVec 160),
  (0xfa386fe3d14ad69b808b#80 ++ 0x8ec47fe3c50a578b8489#80 : BitVec 160),
  (0xe42468f2f178ec9b28be#80 ++ 0xf0f8687a3bd9eed621ba#80 : BitVec 160),
  (0x24e4b8dc7f600d8d3614#80 ++ 0xff00b39c7f6a158d361c#80 : BitVec 160),
  (0xb6b62dfcfdf07fd9f8f4#80 ++ 0xdfedcf03b59d8d4#80 : BitVec 160)]

def rowsN : List ℕ := [
  Nat.lor (Nat.shiftLeft 0x4240070e0306c882834 80) 0x6dd7c465e0344caafa65,
  Nat.lor (Nat.shiftLeft 0x981bf3308af46199b9eb 80) 0x49a2f3108ae46199b96b,
  Nat.lor (Nat.shiftLeft 0xfa386fe3d14ad69b808b 80) 0x8ec47fe3c50a578b8489,
  Nat.lor (Nat.shiftLeft 0xe42468f2f178ec9b28be 80) 0xf0f8687a3bd9eed621ba,
  Nat.lor (Nat.shiftLeft 0x24e4b8dc7f600d8d3614 80) 0xff00b39c7f6a158d361c,
  Nat.lor (Nat.shiftLeft 0xb6b62dfcfdf07fd9f8f4 80) 0xdfedcf03b59d8d4]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rows_nat : rows.map BitVec.toNat = rowsN := by decide +kernel

def wireWords : Array ℕ := #[0,
  0x308030608828204982c00080244088b861,
  0x4240070e0306c8828346dd7c465e0344caafa65,
  0x981bf3308af46199b9eb49a2f3108ae46199b96b,
  0xfa386fe3d14ad69b808b8ec47fe3c50a578b8489,
  0xe42468f2f178ec9b28bef0f8687a3bd9eed621ba,
  0x24e4b8dc7f600d8d3614ff00b39c7f6a158d361c,
  0xb6b62dfcfdf07fd9f8f400000dfedcf03b59d8d4,
  0x9c3ff370eaf46d99b9ff6df7f775eaf46dbbfb6f,
  0x424004060000c0000142455046560100c224204,
  0x981bf3000ac4011191cb002033100ac02111010a,
  0x200060c000448800000cc44461c000448a8001,
  0xfe3c6ff3f17afe9ba8bfefd7ffe7e53e5fabfeed,
  0x404001020302800283461138004203408207a64,
  0xfa186f83114a9213808b82003b82050a13010488,
  0x4240070e0306c88283460d0406020104c822020,
  0xe42468f2f178ec9b28befdffec7ffbfdeefefbff,
  0xd078405c0240028da45,
  0xe000688211488013008a9028281a1bc9a254019a,
  0x424005060200c8820146d008004602004883204,
  0x24e4b8fcff706d8d3e34ffd7f7fdff7e5daffe7d,
  0x2080106000082000d7446180144822c861,
  0x20c0b88c1f4001051600920033981f4a11050418,
  0x4240070e0306c88283400000464c0300808d844,
  0xb6b62dfcfdf07fd9f8f46dd7cdfffcf47ffbfaf5,
  0x6dd7c001200444a22221,
  0xb2922d8c1dc01351d0c00000099a1cc033510090,
  0x9818632080404099808b08807300800041898009,
  0xfa3bfff3dbfef79bb9ebcfe6fff3cfee779bbdeb,
  0x390100ab421003960412280100ae420103962,
  0x62200cc3510a9602000086440ce3450a16020480,
  0x800060308070609928aa40a060100ac06090212a,
  0xfc3ffbf2fbfced9bb9fff9fafb7abbfdefdfb9fb,
  0x181b93000a840100914109029300802401099841,
  0x642408c271088c020014b058086a31198e460090,
  0xb0100a60018930004900b3100a6001893008,
  0xbcfffbfcfff46d9dbfffffa2f39cffee759dbf7f,
  0x981b43208094601089eb00a24000808460108963,
  0x24e408cc75000c040614b600008c750a14040614,
  0x9012213088f06199b8e00000011088e021199840,
  0xbebffffcfff47fd9f9ff49a2fffedef47bd9f9ff,
  0x809d20002040000010b49a2f20002044080212b,
  0x26a40ccc75001e40401400000cee54101a404094,
  0xe02068e2d148c49b008a80c06862010846820088,
  0xfe3c6ff3f17afe9ba8bffefc7ffbffdbffdfa5bb,
  0x1a1807010002120080010e041781c40211098401,
  0x4040010203028002834703800183ad1a8542132,
  0x202028c05140048900008e003380450a15890408,
  0xfefcffffff6adf9fb69fffc4ffffff6a578fb69d,
  0xda184723800ad212808b00c44c63800042028081,
  0x4c4901c2e20090436147100801c3a6000043214,
  0xb2302de0d1405699808000000de2c40013098080,
  0xfebe6ffffdfaffdbf8ff8ec47fffddfa7fdbdcdd,
  0x48084203000a8002000b8ec47201010a44820409,
  0x486001c2cb0294078740000001c18f028505854,
  0x242428d071600c892014f00020183b4804842018,
  0xe4e4f8feff78ed9f3ebefff8fbfe7ffbffdf37be,
  0xc00040228018e01208aa00f848620091ea5201a2,
  0xc0900c0e00010416000f009384442211091604,
  0xa42428f0f1706c9928b40000087a18d02a500090,
  0xf6b66dfefdf8ffdbf8fef0f86dfefff9ffdff9fe,
  0x4000400200088002000af0f860002309c486212a,
  0x1292050c0c801340d04000000584c4201109d844,
  0x24a428dc7d600d8930140000019c5c6011091014,
  0xb6f6bdfcfff07fddfef4ff00bffefffa3fddfedc,
  0x409000020000040600ff00b200230a04842608,
  0x9212052080907250c8e000000c6280902a50c8c0,
  0x0,
  0x2080004088000008804000800040888001,
  0xfa386ff3d17af69ba8abcfc6ffe3c52e578bbce9,
  0x1000302000282041028000002400003860,
  0xfa386fc3514a9613808b86443fe3450a17030488,
  0x3080306088282040804000000040802020,
  0xe42468f2f178ec9b28bef9fae87abbfdeedeb9fb,
  0x9028000802400089841,
  0xe42468c271488c13009eb078287a3bd9ae56019a,
  0x1000200088200049008000002000883000,
  0x24e4b8fcff706d8d3e34ff82f39cff6e558dbe7d,
  0x2080106000082000824000800440008861,
  0x24e4b8cc7f400d051614b600339c7f4a1505061c,
  0x3080306088282000000000802000089840,
  0xb6b62dfcfdf07fd9f8f44982cdfedcf47bd9f8f5,
  0x4982c000000440802021,
  0xb6b62dcc7dc01f51d0d400000dfe5cd03b514094,
  0x98386360c0404499808b0cc47761c000458b8009,
  0xfe3ffff3fbfeff9bb9ffeff7fff7effe7fbbffef,
  0x40790102ab429003974613380142af428307b66,
  0x62000c83110a9202000082000882050a12000480,
  0x84246070e0706c9928be60f060702ad06c92212a,
  0xfc3ffbf2fbfced9bb9fffdffff7ffbfdeffffbff,
  0x181b93000a84010091410d079705c0240129da45,
  0x600008821108800200009008080a110982440090,
  0x424b0506a600d8930146d00b3146a600589320c,
  0xbcfffbfcfff46d9dbffffff7f7fdfffe7dbfff7f,
  0x981b43208094601089eb00f7446180946832c963,
  0x20c0088c15000004060092000088150a10040410,
  0x94362170e8f06d99b8f400000574c8f02919d844,
  0xbebffffcfff47fd9f9ff6df7fffffef47ffbfbff,
  0x809d20002040000010b6df7f201220444a2232b,
  0x22800c8c1500124040000000088a140012400090,
  0x20004040000400000004440461400004020000,
  0xfe3c6fe3f14ade9b809faed57fe7e51a5fabc68d,
  0x404000020000800001420110004201008204204,
  0xfa186fa3914ad29b808b8a807b82850a53898489,
  0x424004060000c0000142050006020100c020000,
  0xe42468f2f178ec9b28bef4fd6c7f7bd9eef663be,
  0x4050405400000204204,
  0xe00068b29178e09b28aad0a8681a1bc9e2d421ba,
  0x424004060000c00001424000004600004000204,
  0x24e4b8dc7f600d8d3614ff55b7fd7f7a1daf761c,
  0x550461001008224000,
  0x20c0b89c1f60018d3600db00b3981f6a118d3418,
  0x424004060000c00001400000464401008004004,
  0xb6b62dfcfdf07fd9f8f424550dfffcf03f7bdad4,
  0x24550001200004220200,
  0xb2922dbc9df073d9f8e00000099a9ce0335998d0,
  0x9818630000400011808b00003300000001010008,
  0xfa3bffe3dbced79b91cb8ee47ff3cfca779b858b,
  0x390000a8401001140002000100ac020100102,
  0x62200ce3d10ad68a00008ec44ce3c50a568a8481,
  0x8000600000400011008a002020100ac02010010a,
  0xfc3ffbf2fbfced9bb9fff0f87b7a3bd9efd721ba,
  0x181b93000a840100914100001300000001010000,
  0x642408f2f138ec8a2834f0d8486a3119cec620b0,
  0xb0000a4001011000000033100a4001010008,
  0xbcfffbdc7fe40d9db7dfff20b39c7fea359d371e,
  0x981b43000084001081cb00200000008020100102,
  0x24e408dc75200c8c2614ff00808c752a148c3614,
  0x9012210008c0011190c00000011008c021110000,
  0xbebffffcfff47fd9f9ff00203ffedef03b59d9de,
  0x809d20002040000010b0020320002000000010a,
  0x26a40cfcf5307ec8683400000ceed4301a48d8d4,
  0x983bf370caf46599b9eb4de6f771cae4659bb96b,
  0x981bf3100af42111b9eb4122b3100ae42111396a,
  0x200060c0004488000000c04060000044820000,
  0xe42468f2f178ec9b28befcfc6c7bfbd9eedea1bb,
  0xc040401c00000088001,
  0xe40468923178a81328bef038281a3bd9aa5421ba,
  0x2000404000048800000c000000400004880000,
  0x24e4b8fcff604d8d3614ffc4f7fdff6a558fb61d,
  0x2080004000000000c44461800040028001,
  0x24c4b89c3f6009053614f300b39c3f6a1105361c,
  0x200060c0004488000000000460c00000088000,
  0xb6b62dfcfdf07fd9f8f40cc44dffdcf07fdbd8d5,
  0xcc44001000044820001,
  0xb6962d9c3df03b51f8f40000099e1cf03b5158d4,
  0x9818633080706099a8ab4982f30080244189b869,
  0x66240cc3710a9e020014a6550ce7651a1e224684,
  0xe42468f2f178ec9b28bee0d0686221184e8220a8,
  0xfe3c6ff3f17afe9ba8bfffffffffffffffffffff,
  0x1a1807010002120080010f079785c4261129de45,
  0x102800181ac1a0540112,
  0x242428d071600c892014ef00b384652a1589360c,
  0xfefcffffff7aff9fbebfffd7ffffff7e5faffefd,
  0xda184723801af21288ab00d74c6380144a22c8e1,
  0xc0900c0e0001041600100000181a4000040010,
  0xb6342df0f1707e99a8b400000de6c4301b09d8c4,
  0xfebe6ffffdfaffdbf8ffefd7fffffdfe7ffbfefd,
  0x48084203000a8002000befd7f201210e44a22629,
  0x82000c0c80014050400000001818c020500010,
  0x9c1ff330aaf46999b9ff69b3f314aaf469b9fb6f,
  0x981bf3208ac4419991cb08a073108ac06199810b,
  0x404001020302800283460100000201008002020,
  0xe42468f2f178ec9b28bef1fbe87e3bfdeef67bfe,
  0x1038004002400205a44,
  0xe02068e2d148c49b008a90e8687a1bc9e6d6019a,
  0x404001020200800201461008004202000003204,
  0x24e4b8dc7f702d8d3e34ff13b39c7f7e1dad7e7c,
  0x102000082000130000001408204860,
  0x20e0b8cc5f40058d16009e0033985f4a158d0418,
  0x404001020302800283400000004003008005844,
  0xb6b62dfcfdf07fd9f8f461138dfefcf43b79faf4,
  0x61138000200400202220,
  0xb2b22decddc057d9d0c000000dfadcc033598090,
  0xfa1bffb39bfef39bb9ebcba2fb928fee7399bdeb,
  0x390308ab46188396049a2c0108ae46098b963,
  0xe000688211488013008a80002802010802000088,
  0xfe3c6ff3f17afe9ba8bff2f87bfa3fdbffd725ba,
  0x1a18070100021200800102001380040211010400,
  0x4240070e0306c88283470f840783ad1ecd62132,
  0x2000288011400001000082003380050a11010408,
  0xfefcffdf7f6a9f9fb69fff00bb9e7f6a178d369c,
  0xda184703000a9212808b00000802000002000080,
  0x4e4905c6e200d8c36147d00801c7a60048c3214,
  0xb2102d8011401211808000000982040013010080,
  0xfebe6ffffdfaffdbf8ff82003ffeddfa3b59dcdc,
  0x48084203000a8002000b82003200010a00000408,
  0x4a6007cecb06dc878740000047cd8f02858d854,
  0x9c3ff370eaf46d99b9ff69f2f370aaf46d9bb96b,
  0x981bf3000ac4011191cb0922b3108ae42119994b,
  0xfe3c6ff3f17afe9ba8bfeed47fe3e51a5f8ba4a9,
  0xfa186f83114a9213808b8e043f83c50a13098489,
  0x424005060200c88201460000000200004802000,
  0x24e4b8fcff706d8d3e34ffd0f3fc7f7a5d8f363c,
  0x2080106000082000d04060001048020020,
  0x20c0b88c1f40010516009f00b39c5f6a110d161c,
  0x4240070e0306c88283400000060001008000000,
  0xb6b62dfcfdf07fd9f8f460d04dfefcf07fdbf8f4,
  0x60d04000200044822020,
  0xb2922d8c1dc01351d0c000000d9edce03359d8d4,
  0x800060308070609928aa49a2e0108ae46098b96b,
  0x642408c271088c020014b45d0c6f71198e664294,
  0xe02068e2d148c49b008a8cc46c63c108468a8089,
  0x4040010203028002834713b801c3af5a8747b76,
  0x242428d071600c892014fd00a01c7b68048c321c,
  0xe4e4f8feff78ed9f3ebeffffffffffffffffffff,
  0xc00040228018e01208aa00ff4c638095ea72c9e3,
  0xc0900c0e000104160002001380040211010400,
  0xa42428f0f1706c9928b400000c7ed8f02a58d8d4,
  0xf6b66dfefdf8ffdbf8fefdffedfffffdfffffbff,
  0x4000400200088002000afdffe001230dc4a6232b,
  0x1292050c0c801340d04000000180040011010000,
  0x981bf3308af46199b9eb4da7f715cae461b9fb6f,
  0x981bf3308af46199b9eb40a073100ac06191212a,
  0xfa386fe3d14ad69b808b8fc7ffe7c52e57abdecd,
  0xfa386fe3d14ad69b808b82c07be2050a57830488,
  0xd008004402000081204,
  0x24e4b8dc7f600d8d3614ff07b79dff6e15adfe5d,
  0x7040180040020c841,
  0x24e4b8dc7f600d8d3614f20033983f4a15852418,
  0x404c0200008d844,
  0xb6b62dfcfdf07fd9f8f40d078dffdcf43b79dad5,
  0xd078001000400200201,
  0xb6b62dfcfdf07fd9f8f4000009fa1cd03b510090,
  0xf81bfbb29bfce19bb9ebd9aafb1a9bede3ddb9fb,
  0x181b93308ab46188b9614982d30080244189b861,
  0xfa386fe3d14ad69b808b9eec7ffbdfcbf7df859b,
  0x1a380761c002568880010ec457e1c402558b8401,
  0x20002880114000010000900020181b4800040018,
  0xe4e4f8de7f688d9f369eff28bb9e7febb7dd379e,
  0xc000400200088012008a002808020081a2500182,
  0x4e4905c6e200d8c36146f009384642215893604,
  0xa00028801140001100800000081a18c022500090,
  0xf6b66dfefdf8ffdbf8fe90282dfedff9bb5dd9de,
  0x4000400200088002000a9028200003098004010a,
  0x16b6057cecb07fc8f874000005e4c4301909d844,
  0x9c3ff370eaf46d99b9ff6da2f314eae46599bb6f,
  0x981bf3208ad4611199eb00a273108ac46111896b,
  0xfe3c6ff3f16ade9ba09fefc4ffe7e52a578bb68d,
  0xfa186fa3914ad213808b82c47fe3850a53038489,
  0xe42468f2f178ec9b28befdf8e87e7bf9eede33be,
  0xe00068a29158e01308aa90f8687a1bd9ea5601ba,
  0x424005060200c88201400000004402000081004,
  0xb6b62dfcfdf07fd9f8f46d008dfefcf03fd9fad4,
  0x6d008000200004802200,
  0xb2922dac9dd07351d8e000000dfa9cd03b51c8d0,
  0xb0308a70618938204982f3108a644189b869,
  0x24e408cc75000c040614b65504ed751a1c264614,
  0x202028e0d140448900008ec477e1c50a558b8409,
  0x4c4901c2e3029043e347113801c3a7408247a74,
  0x242428f0f1706c892834f0d060783b584c862038,
  0xc0900c0e00010416000f079785c4261129de45,
  0x24a428fcfd706d893834000005fcdc701909d854,
  0xb6f6bdfcfff07fddfef4ffd7fffffffe7ffffefd,
  0x409000020000040600ffd7f201230e44a62629,
  0x9212050000801250c0c000000802008022500080,
  0x981bf3308af46199b9eb49f7f7718af469bbf96b,
  0x981bf3100ae40199b1cb4920b3100ae02199310a,
  0xfa386fe3d15af69b88ab8ed77fe3c51e5fabcce9,
  0xfa386fc3514a969b808b8e003b82450a17890488,
  0xe42468f2f178ec9b28bef0ff6c7bbbddeef6e9fb,
  0xe42468d271688c9b209ef028281a3bc9a6d4219a,
  0x208010600008200000046080100800c840,
  0xb6b62dfcfdf07fd9f8f400d74dffdcf47b7bd8f5,
  0xd74001000440220021,
  0xb6b62ddc7de01fd9f0d40000099e5ce033591094,
  0xb8dbfbbc9ff4619dbfebdba2f3989fee719dbd7b,
  0x981b433080b46098a9eb49a2c00080a46098b963,
  0xfaf8ffefdf4ad79f968b9ec47ffbdf4a578f8499,
  0xda384763c00ad69a808b0cc44c63c000468a8081,
  0xe4e4f8feff78ed9f3ebef2f87bfa3fdbffd725ba,
  0xc4244072e038ec9a28be60f848622091eed221a2,
  0x2080288c1d4001011000000001981c4011010010,
  0xb6f6bdfcfff07fddfef492003ffedffa3b5ddcdc,
  0x40900002000004060092003200030a00040408,
  0x96360570e0b07ed8e8f400000c66c0b02a58d8c4,
  0x9c3ff370eaf46d99b9ff49a2f774caf46999f96f,
  0x981bf3000ac4011191cb49a2f3100ac46191212b,
  0xfe3c6ff3f17afe9ba8bf8ec47fe7c53a5f8bdccd,
  0xfa186f83114a9213808b8ec47b83050a57830489,
  0xe42468f2f178ec9b28bef0f86c7efbf9eedef9fe,
  0xe000688211488013008af0f8681a3bc9e6d621ba,
  0x24e4b8fcff706d8d3e34ff00b7fcff7a1d8dfe5c,
  0x20c0b88c1f4001051600ff00b3983f4a15852618,
  0x9012213088f06199b8e04982c11088e46199b861,
  0x26a40ccc75001e40401424550cef74101e624294,
  0xb2302de0d140569980800cc44de3c400578b8081,
  0x486001c2cb0294078746113801c38f428707a74,
  0xa42428f0f1706c9928b460d0487a38d06ed220b0,
  0x1292050c0c801340d0400d078585c4241129da45,
  0x24a428dc7d600d8930146d00819c7c6015893214,
  0x9212052080907250c8e000d74c6380946a72c8e1,
  0x981bf3308af46199b9eb6df7f311aae465bbbb6b,
  0x981bf3308af46199b9eb002033108ae02119994a,
  0xfa386fe3d14ad69b808befd7ffe3e50e57aba6a9,
  0xfa386fe3d14ad69b808b82003fe2c50a13098488,
  0xe42468f2f178ec9b28befdffe87b3bddeef623bb,
  0xe42468f2f178ec9b28be9028287a1bd9aa54019a,
  0x24e4b8dc7f600d8d3614ffd7f39d7f6e55af363d,
  0x24e4b8dc7f600d8d36149200339c5f6a110d141c,
  0xba9bffbc9ff473d9f9eb49a2fb9a9ee473d9b9fb,
  0x809d23082346088292b49a2f20082244088b96b,
  0xfaba6fefddcad7dbd0cb8ec47ffbddca77db8499,
  0x48284263c00ac48a000b8ec47661c10a448a8409,
  0xf6b66dfefdf8ffdbf8fef0f869fa3fd9ffd721ba,
  0x44244072e038ec8a283ef0f860602319cc86212a,
  0xb6f6bddc7fe01fddf6d4ff00bb9e7fea37dd369c,
  0x464905062200c8c2614ff00b204632a048c360c,
  0x9c3c6370e0706c99a8bf6dd7f765e0344dabfa6d,
  0x424005060302c0028346557846560340c227a64,
  0x8000602080404099008a00806000000040800008,
  0xfc3c6bf2f178ec9ba8bff8f87b7abbd9efdfa1bb,
  0x1818030000000000800108001300800001098001,
  0x642408d27138ac022834f078087a3bd9ae5621b2,
  0x200000400089000008003300000001890008,
  0xbcfcfbfcff604d9db69fff80f39cff6a558db61d,
  0x9818432080004010808b00804000800040008001,
  0x24e498dc7f200d043614f700809c7f6a14043614,
  0x9010212080404099808000000100800001098000,
  0xbebe6ffcfdf07fd9f8ff08807ffedcf07bd9d8dd,
  0x808420000000000000b08807200000040800009,
  0x26a60cdc7db03f40787400000cfe5cf03a5058d4,
  0x200070c030648828204dc6c461c024448ab861,
  0xfa1bff831bce931391cb82203b920fca3311058a,
  0xe02068f2d178e49b28aac0e068720bc8669221aa,
  0xfe3ffff3fbfeff9bb9fffffefffbffffffdfbdfb,
  0x1a1b97010a86130091410f069781c42611099c41,
  0x404000020000800001430180008301188440010,
  0x2020b8d05b6005893000cf00b3904f6a15893408,
  0xfefffffffffeff9fbfffffe6ffffffee779fbfff,
  0xda1b4723809ef21289eb00e64c638084621289e3,
  0x4c4000c2400080406143000000c300000040214,
  0xb2322df0d9f07799b8e000000df2cce0331998c0,
  0xfebffffffffeffdbf9ffcfe6ffffdffe7fdbfdff,
  0x4809d203020e8002010bcfe6f201030e4482252b,
  0x484000c2400084040140000000c101008404014,
  0x4279070eab46d8839746df7c475eaf46cbafb67,
  0x4240060e0004c8800142cd54465e0104caac205,
  0x10003020002820402000100ac020102122,
  0xe427f8f2fbfced9b39fef1fae87a3bfdeed639fa,
  0x390000a840100114001028000002400001840,
  0xe42468e2f148cc9b009eb0d8686a3119cec60098,
  0x90100a2001003000410080100a6000003000,
  0x24e7b8dc7ff42d8d3f74ff22b39c7fee359d3f7e,
  0x3000000942000096000220000008420100962,
  0x24e428cc75400c8d0614be00338c750a158d061c,
  0x2001008b0210038600000001008e020101840,
  0xb6b7bdfcfff47fd9f9f441228dfedef43b59f9f6,
  0x1900002040000010041228000020400002122,
  0xb6b42decf5405ed9c09400000deed4101b49c094,
  0x66240cf3f13afe8a2834efd7cce7e53e5eaafee5,
  0x4040030a030688828346993c004a03448a8fa65,
  0x602008c251088402000080400862010806020080,
  0xe6246cf3f17afe9b28bef6fc6cfb7fdbfed625ba,
  0x200040100021200000006040481440210000400,
  0x84046030a070689928be70b860183ad1e8d4213a,
  0x202008c051000400000086000080450a14000400,
  0x66e4bcdf7f6a9f8f3614ff44bfff7f6a178f369c,
  0x42000403000a9202000000440c63000002020080,
  0x4c4b01c2e60098d36147900b31c3a60018d321c,
  0x22200cc051001600000000000ce2440012000080,
  0xf6b62dfffdfaffdbf8f486440dffddfa3f5bdcd4,
  0x40000003000a8002000086440001010a04020400,
  0x9496213cacf069d9f8f40000011c98f02959d854,
  0x84246070e0706c9928be6df7e475eaf46cbafb6f,
  0x424004060000c0000142d578465e0340c2ada45,
  0xfa386ff3d17af69ba8abcee47ff3cfca779ba5ab,
  0x7a380fc3510a960280018e441fe3c50a170b8481,
  0x2010006000892000400020100a4000802008,
  0xa4e4f8fcff706d9d3ebeffa0f39c7fea759d373e,
  0x800040208010601008aa00a04000008060100122,
  0x24e498cc7f000d041614bf00938c752a150d1614,
  0x800020308070609928a00000001008c020100000,
  0xb6b66dfcfdf07fd9f8fe40a06dfedef07bd9f9fe,
  0x400000000000000a40a0600002004080212a,
  0x36b60dcc7d801f40d05400000deed4301b49d8d4,
  0x4240070e0306c88283469d2c060a0344c8ab861,
  0xf81bfb821bcc811391cb90283b1a1bc9a355019a,
  0xf8386be2d148c49b808b88c07b628108478b8089,
  0x40790102ab429003974713a80183af5a8543972,
  0x2424b8d07b600d893014f900b3183b68058d3018,
  0xfcfffbfefffced9fbffffffafbfeffffffdfbfff,
  0xd81b4322809ce01289eb00fa48628095ea5289e3,
  0xc0000c04000004060006000084440210000604,
  0xb43629f0f9f06d99b8f40000097a98f02b5998d0,
  0xfebffffefffcffdbf9fff9fafffefffdffdff9ff,
  0x4809d202020c8002010bf9faf200230dc486212b,
  0x280040c04001240400000000484440010004004,
  0x1c3f9370eab46d88b9756dd7d765e0344dabfa65,
  0x4240070e0306c88283464d5446560104ca26224,
  0xfa3bffe3dbced79b91cb8fc6ffe3c52e578b9cc9,
  0xe2206ce3d14ad69b008a86c46ce3450a56820488,
  0x90000a000100100009009300002001091000,
  0x3cffbbdc7fe40d8db755ff02b39cff6e158dbe5d,
  0x181b030000840000814100020000800400008841,
  0x24e428dc75600c8d2614f600209c7f4a1484261c,
  0x1012010008800100904000000100802001099840,
  0xbebfbffcfff47fd9f9f509029ffedcf43b59d8d5,
  0x809920002040000010109029200000400000001,
  0xa6a42cfcf5707ed968b400000cfe5cd03a504094,
  0x642408f2f138ec8a2834fddfcc6ff13dceeefaf5,
  0x308030608828204d87c405c02440a8fa65,
  0xfe3c6fe3f14ade9b809fbedc7febf51bdfcf8499,
  0x9a18672180425299808b0e847781c40251898409,
  0x242408c071000c000014b0000008310804040010,
  0x64e4b8de7f688d8f3614ff58bbfe7f7b9fcf369c,
  0x400000020008800200000058086200118a420080,
  0xc0b01c0e60018d36004f00b3944e621189360c,
  0x242408c071000c0000140000086a10100a400090,
  0xf6b62dfefdf8ffdbf8f4b0580dfefdf9bf5fd8d4,
  0x40000002000880020000b0580000210984060000,
  0x9292253c8cf073d9f8e000000594cce03119d844,
  0x424b070ea706d8938346dd7f775ea744dabfa6d,
  0x4240060e0106c00083424d74465e0144c22ca65,
  0xfa38fff3db6ad79bb08bcfc4fff3cf6a578bb489,
  0xfa384fe3d10ad612808b86c44ce3c50a56028481,
  0xe424f8f2fb78ed9b38bef9f8fb7a3bf9efdf31ba,
  0xe42448e2f118ec1208beb0f8486a3199ee5601b2,
  0x201008600189300000000110086001091000,
  0xb6b6bdfcfff07fd9f8f44900bffedef03bd9f8dc,
  0x90000200000000004900b200020000802008,
  0xb6b60decf5907e50c8f400000ceed4903a50c8d4,
  0x4240070e0306c8828346d82c004e0244488ba65,
  0xb8dbfb8c1fc4011597cb922033981fca3115051a,
  0xb8386be0d1404499808b8e807380c50a55898409,
  0x4c7901c2eb429043f747122801c3ae420143b76,
  0xa42468f0f1706c9928bef0a060183bc86494213a,
  0x18db930c0e84010497410f029384c42611099e45,
  0xb4b629fcfdf06d99b8f40000019cdce031199854,
  0xbefffffcfff47fddffffffa2fffefffe7fddffff,
  0x849d20002040004070bffa2f200230e4484272b,
  0x200040000001240400000000c6200100a404080,
  0x9c3f4370e0b46c98a9ff6df7c465e0b46cbafb67,
  0x424005060200c8820146d55846560300caa7204,
  0xfa3b6fe3d1def69b89eb8ee67fe3c58e779b8deb,
  0x62202cc3514a968b00008e443fe3450a178b0488,
  0xfc3f6bf2f1fcec9ba9fff0fa687abbddeed6a9fb,
  0x642428d271688c8b2014f058287a3b598ec62098,
  0x901201208090601088e000000000808020108840,
  0xbebf6ffcfdf47fd9f9ff00a24dfedcf47b59d9f7,
  0x809420000040000010b00a24000000440000123,
  0x26a42cdc7d601fc9701400000dfe5c701b495094,
  0x24e408fcf5306c8c2e34ffd7c4edf53e5caefe75,
  0x3080306088282049d7c461803448aaf861,
  0xfefc6feff54ade9f869fbec47feff50a578f869d,
  0xda186723804ad29b808b08c47f638000438b8089,
  0xe4e468fef578ec9f2ebef6f868fe7fdbfed627be,
  0xc00060328078e09b28aa40f868720ad1ead221aa,
  0x24a408cc75000c0000140000008c540010000014,
  0xb6f62dfcfdf07fddfef4b6000dfefdfa3f5dded4,
  0x400000000000040600b6000000210a04040600,
  0x9212253088f073d9f8e000000d7288f02b59d8c0,
  0x94362170e8f06d99b8f46dd7c575e8f46dbbfa65,
  0x424004060000c0000146dd7c46560144ca26225,
  0xfa3a6ff3d9faf79bb8eb8ec47ff3cdea779b9cc9,
  0x6a284ec3510a9602000b8ec47ee3450a56820489,
  0xf43669f2f9f8ed9bb8fef0f8697abbf9efdfb9fa,
  0x642448c271088c02001ef0f8686a3319cec621ba,
  0xb4f6b9fcfff06d9dbef4ff00b39cffea359dbe5c,
  0x24e498cc77000c040614ff00b28c770a1484261c,
  0x4240070e0306c8828344982c464c0344888f865,
  0xba9bff8c1fc41351d1cb00203b9a1ec03351019a,
  0xba386fe0d1405699808b08807fe2c40053898089,
  0x487901c2eb4294079744122801c1af428507976,
  0xa42468f0f1706c9928be40a0687a1ad06ad021ba,
  0x1a9b970c0e841340d14109029784c4241109d845,
  0x24a4b8dc7f600d8930144900b39c5e601189301c,
  0x9a1b472080947250c9eb00a24c6280946a50c9e3,
  0xc2dd270e2346c88293f6df7f665e2344caafb6f,
  0x4240070e0306c88283424550465e0300c2ada44,
  0xfa39ffe3d34ed69b818bcfe6ffe3c70e578ba5ab,
  0xf2302de3d14ad69b808086440de3c50a170b8480,
  0xec2dfaf2f37cec9b29bff9fafa7a3bddeed621bb,
  0xe42428f2f178ec9b28b4b058087a39d9ae560090,
  0x2cedfadc7f640d8d371fffa2f39c7f6e558d373f,
  0x24e428dc7d600d8d3614b600019c7d6a150d1614,
  0x26a40cfcf5307ec868346dd7cceff4345eeafaf5,
  0x308030608828206dd7c001a02444aaba61,
  0xfebc6feff54adedbc09f8ec47fefd51a5fcbc49d,
  0xd8186323804ac09b808b8ec47301810a458b8409,
  0xe6a46cfef578fedb68bef0f86cfe7fd9fed661be,
  0xc00060328078e09b28aaf0f860102bc9e496212a,
  0x26e4bcdc7f601fcd7614ff00bffe7f7a1fcd769c,
  0x40b0100a60018d3600ff00b3102b6a058d3608,
  0xe42468f2f178ec9b28beedd7ec67e13c4eaafaed,
  0x40400102030280028346d178405e0340828fa65,
  0xf83bfbf2dbfce59bb9ebc9e2fb728bec679bb9eb,
  0x181b93100ab42100b961492293108ae42119b963,
  0x202028c051400489000080002000010804800008,
  0xe4e4f8feff68cd9f369effc0fbfe7f6a578f369c,
  0xc00040228008c012008a00c04862000042020080,
  0x4c4901c2e20090436147f00939c7e62110d3614,
  0xa02028e0d1404499008000000862000002000080,
  0xf6b66dfefdf8ffdbf8fe80c06dfeddf87fdbd8dc,
  0x4000400200088002000a80c06000010844820008,
  0x1696051c2cb03b40f8740000059cdcf03959d854,
  0x4240070e0306c8828346cd44461e0104c8aa021,
  0xfa186f83114a9213808b92283b9a1fcbb355059a,
  0x9818633080706099a8ab48a073108ac06199a12b,
  0x66240cc3710a9e020014b65c0ceb751b9e460490,
  0x242428d071600c892014fe0033987f4a158d2418,
  0xfefcffffff7aff9fbebffffcfffffffbffdfb7bf,
  0xda184723801af21288ab00fc4c638091ea5281a3,
  0xc0900c0e000104160001008004002000001204,
  0xb6342df0f1707e99a8b400000dfadcd03b598090,
  0xfebe6ffffdfaffdbf8fffefc7ffffffbffdffdff,
  0x48084203000a8002000bfefc7201230bc486252b,
  0x82000c0c800140504000000004002000005844,
  0x1e3c0771e0327e88a8356fd7d7e5e4365dabfe65,
  0x4240070e0306c88283461d3c06420344ca27a64,
  0x9a1bf7318af67399b9eb4fa6f791cee67199bd6b,
  0x8003f0308af4619939ea41a2e0100ae46090396a,
  0xe001380440211090400,
  0x3efcbfdd7f621f8db615ff04b79dff6a158db61d,
  0x1a18070100021200800100040401800000008001,
  0x24e4b8dc7f600d8d3614f100a01c3b680484321c,
  0x1210050000001200800000000580c40011098000,
  0xbebe2ffdfdf27fd9f8f50e041fffdcf23b59dcd5,
  0x80802010002000000010e041201000200000401,
  0xa4a628fcfdf06dd978f40000087e18f02a5058d4,
  0x4240070e0306c8828347dffc47dfaf5ecfefb77,
  0x200060c000448800000dc7c465c02444aada45,
  0x9c1ff330aaf46999b9ff79baf318baf5e9ddb97b,
  0x981bf3208ac4419991cb0982f300802441899849,
  0x4040010202008002014700000183a4000042010,
  0x24e4b8dc7f702d8d3e34ff38b39c7ffbbddd373e,
  0x1020000820003800000091a8500122,
  0x20e0b8cc5f40058d16008f00b384452a1589160c,
  0x40400102030280028340000001818d028500010,
  0xb6b62dfcfdf07fd9f8f470380dfefef1bb5df9f6,
  0x70380000220180042122,
  0xb2b22decddc057d9d0c000000de6c4201309d8c4,
  0x242428f0f1706c892834efd7f7e5e53e5dabfe6d,
  0x4040030a0306800283461d7c465a0344822fa65,
  0xb83bfbf0dbf46599b9ebcfa2f390cfee7599bd6b,
  0x981bd3308ab46110b9eb41a2c0108ae46010b963,
  0xe42468f2f178ec9b28befef87bfa7fdbffdf25ba,
  0xc4044032a038e81228be70f8487a3ad1ea5621b2,
  0x202028c051400489000000000180440011090000,
  0xb6b62dfcfdf07fd9f8f48e003ffeddfa3fd9dcdc,
  0x8e003200010a04800408,
  0x9696053cacb07b50f8f400000c7e98f02a50d8d4,
  0x4240070e0204c8820146dc4c465e020448ab205,
  0xfad8ff8f1f4a9317968b92003b9a1f4a13050498,
  0x9818f3308a604199b08b4980f3108a604189b009,
  0x66e40ccf750a9e060614b6440cef750a16060694,
  0xe42468f2f168cc9b209ef0c0687a3b4846862098,
  0x1ad8970d0e02130496010f049785c42211099605,
  0xb6b42dfcfd605f99b09400000dfedc6013099094,
  0xfefefffffffaffdffeffffc4fffffffa7fdffedd,
  0x4848d203020a8006060bffc4f201230a44862609,
  0x2000000902040486000000000009028504840,
  0xde3c4773e03afe9aa8bf6dd7cc67e0344eaafae5,
  0x424005060302c8828346d13800460340ca87a64,
  0xda1bf7338afef39bb9eb49e6ff738ae4639bb9eb,
  0x3b0100af4218939604922b3100ae42199396a,
  0xfe3c6ff3f17afe9ba8bff0fc6c7bbbd9eed6a1bb,
  0x242428d071702c892834f03820183bd9acd4213a,
  0x9210052080005210808000000c62800002008080,
  0xfebe6ffffdfaffdbf8ff00c44dffdcf07b5bd8d5,
  0x48084203000a8002000b00c44001000040020001,
  0x24a628dc7df02dc978740000019c5cf039595854,
  0x4e4907cee306d8c3e347dd7c47dfa744caefa75,
  0x200060c010648808200cd74461c0144caac861,
  0x9cdff33caef4699dbfff79a2f31cbae4619dbb7f,
  0x981b632080d4609989eb08a2730080846199896b,
  0xe4e4f8feff78ed9f3ebef1f8e87e3bf9eed633be,
  0xe02068e2d158e49b08aa80f868620199eed201aa,
  0x484001c2c20090030140000001c186000001014,
  0xb6f6bdfcfff07fddfef471008dfefef03b5dfad4,
  0x40900002000004060071008000220000042200,
  0xb2322de0d1d076d9c8e000000de2c4903b59c8c0,
  0xb6342df0f1707e99a8b46dd7cde7e4345fabfae5,
  0x40400102030280028346dd7c00520344ca27a65,
  0xba3bfff0dbf47799b9eb49a2fff2cee47399b9eb,
  0x80bd2100ab42100396b49a2f2100ae46090396b,
  0xf6346df2f178fe9ba8bef0f86dfaffd9ffdfa1ba,
  0x440440122038a802283ef0f860183bd9ecd6213a,
  0xb6f4bdfcff605f9db694ff00bffeff6a178db69c,
  0x4c4901c2e2009043614ff00b21c3b6a0484361c,
  0x4240070e0306c8828340cc44465c0304c8ad845,
  0xfa9a6f8f1dca9353d0cb82003b9a1dca33510498,
  0x981a633088f06199b8eb0880731088e061999849,
  0x66a40ccf750a9e42401486440cef551a1e424494,
  0xe42468f2f178ec9b28be80c0687a19d86ed20098,
  0x1a9a070d0c821340d0410e041785c4221109dc45,
  0x24a428dc7d600d8930148e00339c5d6a1589141c,
  0xda1a4723809af252c8eb00c44c6380906a52c8c1,
  0x4c2c4273e03aec8a283fefd7f665e13e4caafe6d,
  0x4240070e0306c88283461138464e0340828fa64,
  0xd81bf3338afee19bb9ebcfe6f3118bee659bbd6b,
  0x9013b1308af46199b9e0412281108ae42119b962,
  0xec2c6af3f17aec9b28bffefc7a7b3bdbeed625bb,
  0xa42428f0f1706c9928b47038087a3ad1aa5421b2,
  0x6cecfadf7f6a8d8f361fffc4f39d7f6a558f361d,
  0x24e4b8dc7f600d8d36147100819c7e60110d3214,
  0x4a6007cecb06dc878746dd7c47df8f46cfafa75,
  0x200060c000448800006dd7c461e00444aaa221,
  0x9c9ff33caef469d9f9ff49a2f31c9af469d9f97f,
  0x9819f32082444099818b49a2f30082044189a12b,
  0xe4a668fefdf8eddb78fef0f8687e3bf9eed679fe,
  0xe02068e2d148c49b008af0f868622309c68621aa,
  0x24e6b8dc7ff02dcd7e74ff00b39c7ffa3ddd7e5c,
  0x2060b8c05340048d0600ff00b380670a158d2608,
  0x242428f0f1706c892834fdd7e47dfb7c4caefa7d,
  0x208010600008200dd7c465c034482ada65,
  0xbc3ffbf0fbf46d99b9fff9a2f318bbec659db97b,
  0x981bd3208a94611099eb09a2d30080a461199963,
  0xfe3c6ff3f16ade9ba09ffec47ffbff4a578fa499,
  0xda184723800ad212808b0ec45fe3c402530b8481,
  0x242428d071600c89201400000018184000000010,
  0xb6b62dfcfdf07fd9f8f4f0002dfefff83fddf8dc,
  0xf0002000230804842008,
  0x9292052c8c907350d8e000000de6c4b03b59d8c4,
  0x4240070e0306c8828346dd0c06460304c8a3224,
  0xe0c0f88e1f488117168a92283b9a1fcbb355059a,
  0x8000f0308a70619938aa49a0f3100ae06199312a,
  0x64e408ce75088c060614b65808ee751b9e460694,
  0xe02068e2d148c49b008a8ec07be2450a578b0488,
  0x4c4901c2e3029043e347138801c3af1a8543336,
  0xa4a428fcfd706d9938b4000009fe5cf03b591094,
  0xf6f6fdfefff8ffdffefefff8fffefffbffdffffe,
  0x4040d00202088006060afff8f200230bc486272a,
  0x1212050000801240c0400000040080000000c840,
  0xc4244072e038ec9a28be6dffcc67e0b5eefafbe7,
  0x424005060200c8820146d078405e02404a8fa45,
  0xd81bf3328afce19bb9eb49fafb728af5ebdbb9eb,
  0x181bb3100ae40189b1414902b3108a640189b849,
  0xfa386fe3d15af69b88ab8efc7fe3c59bffdb85ab,
  0x3a382fc15142168980018e043781c50a15898409,
  0x800000208010601008a00000086200902a500080,
  0xf6b66dfefdf8ffdbf8fe00f84dfedcf1fb5bd9f6,
  0x4000400200088002000a00f840000001c0020122,
  0x36b62ddc7de01fc9f0540000059cdc601109d854,
  0x4e4907cee306d8c3e346fd7d7e5e4365dabfe65,
  0x4240070e0306c88283460d74461a0144ca2e861,
  0x98dbf33c8ef4619dbfeb4fa2f394cee67199bf6f,
  0x981b633080f46099a9eb40a260108ac46090a96b,
  0xfaf8ffefdf4ad79f968b8fc4ffe7c52a578b968d,
  0xfa386fe3d14ad69b808b80c46c63810846828089,
  0x80000c0c000100100000000184442011091004,
  0xb6f6bdfcfff07fddfef40f009ffedcf23b59ded4,
  0x4090000200000406000f009200000200000600,
  0xb6362df0f1f07ed9e8f400000c7a98d02a50c8d0,
  0xa42428f0f1706c9928b46dd7cc7ff8f46efafaf5,
  0x6dd7c405e02444aafa65,
  0xbc3ffbf0fbf46d99b9ff49a2fb7a9af46bd9b9fb,
  0x181bd3000a840100914b49a2f30082244189b96b,
  0xfe3c6ff3f17afe9ba8bf8ec47ffbddda7fdb8499,
  0x5a184703000a9202800b8ec47781c50a558b8409,
  0xa4e4b8fcff706d9d3eb4ff00bbfe7ffa3fdd369c,
  0xc0900c0e0001041600ff00b384672a158d360c,
  0x4240070e0306c88283460d04464e0304c8af864,
  0xf2926d8e1dc89353d0ca9028299a1fc9b355019a,
  0x9012613088f06199b8ea40a061108ae06199b96a,
  0x66a40cce75089e424014b0580cee75199e464094,
  0xf2306de2d148d69b808a80c06de2c508578b8088,
  0x486001c2cb0294078747038001c3af1a8547976,
  0x24a428dc7d600d893014f000219c7f68158d301c,
  0xd21245228098f252c8ea00f84c628091ea52c9e2,
  0x44244072e038ec8a283efdffe465e33dccaefb6f,
  0x4240070e0306c8828340d078465c0340828da45,
  0xd81bf3328afce19bb9ebf9faf310abede59fb96b,
  0x981bb3308af46199b9e10902931088e421199841,
  0xfa386fe3d14ad69b808bfefc7fe3e70bd78fa5ab,
  0xba382fe1d142569980810e041fe3c40213098481,
  0x64e4f8de7f688d8f361efff8f39c7f6bd58f373e,
  0x24e4b8dc7f600d8d36140f00939c5c6211091614,
  0x16b6057cecb07fc8f8746dd7c5e5e4345dabfa65,
  0x4240070e0306c8828346dd7c06120144ca22221,
  0x9a9bf73c8ef473d9f9eb49a2f794cee47199f96f,
  0x8809f2308274609929ab49a2f2100ac46090212b,
  0xfaba6fefddcad7dbd0cb8ec47fe7c52a578bdccd,
  0xe8286ae3d14ac49b008b8ec47a63010a46820489,
  0x36f6bddc7fe01fcdf654ff00b79cff6a158dfe5c,
  0x2464b8d073600c8d2614ff00b2183b4a04842618,
  0x24a428fcfd706d8938346dd7c5fdfc745dabfa75,
  0x208010600008206dd7c461a0144ca2ea61,
  0xbcbffbfcfff46d99b9ff49a2f39cdee47199b97f,
  0x981bd3208294601089eb49a2f20082846090a96b,
  0xfebc6ffffd6adf9bb09f8ec47fffdd6a578b949d,
  0xda184723800ad212808b8ec47e63810a46828489,
  0xe4a468fefd78ed9b38bef0f869fe7ff9ffdf31be,
  0xc00040228018e01208aaf0f868622399eed621aa,
  0x4240070e0306c8828346d008464e0300c88fa44,
  0xb2d2bd8c1fc01355d6c092003b9a1fca33550498,
  0x9012b1308af06199b8e04900b3108ae02199b848,
  0x26e40ccc75001e444614b6000cee751a1e444694,
  0xb2302de0d140569980808e003fe2c50a17898488,
  0x4c6901c2eb029447e747100801c3af028547a54,
  0xa42428f0f1706c9928b4f000287a3bd82ed42098,
  0x12d2950c0e801344d6400f009784c4221109de44,
  0x4649070e2306c8c2e34ffd7f665e33e4caefe6d,
  0x4240070e0306c88283400d74465c034482ad865,
  0x985bf3308af4619dbfebffa2f310abee659dbf6b,
  0x981b633088f46199b9eb00a2411088e461199963,
  0xfa78ffe3d34ad69f868bffc4ffe3e70a578fa689,
  0xfa386fe3d14ad69b808b00c44de3c400530b8081,
  0xe464f8f2f378ec9f2ebefff8fa7a3bdbeed627ba,
  0xe42468f2f178ec9b28be00f8487a18d1ea5201b2,
  0x96360570e0b07ed8e8f46dd7cc67e0b46efafae5,
  0x424005060200c8820146dd7c005602444aa3225,
  0x9a1bf7308af473d9f9eb49a2ff728af46bd9f9eb,
  0x809f2100a640189310b49a2f3100a644189312b,
  0xfa3a6fe3d1daf6dbc8eb8ec47fe3c59a7fdbccc9,
  0x68286ac3514a848b000b8ec47381450a558b0409,
  0xf6366df2f1f8fedbe8fef0f86c7abbd9eed6e9fa,
  0x642468d271688c8b201ef0f860183b49c486213a]

def decodeW : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => if v == 0 then [] else wireWords[v % 1024]?.getD 0 :: decodeW n (v / 1024)

def decodeGroup (packedStates : List ℕ) : List (ℕ × List ℕ) :=
  packedStates.map fun v => (v % 16, decodeW 12 (v / 16))


def g1_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008431, 0x1c060140400c02004430, 0x70180501003004091, 0x70180501003008091, 0x1c060140400c02004090, 0x7018050100200c431, 0x1c060140400803004430, 0x701805010020040a1, 0x7018050100200c0a1, 0x1c0601404008030040a0, 0x70180500c02010441, 0x1c060140300804004440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_1 : ∀ m ∈ g1_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_1 all_nil (by decide +kernel)

def g1_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403008452, 0x70180500c02004451, 0x70180500c02010451, 0x1c060140300804004450, 0x70180500c02010461, 0x1c060140300804004460, 0x1c0601403008472, 0x70180500c02004471, 0x70180500c02010471, 0x1c060140300804004470, 0x70180400c02014481, 0x1c060100300805004480]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_2 : ∀ m ∈ g1_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_2 all_nil (by decide +kernel)

def g1_3 : List (ℕ × List ℕ) := decodeGroup [0x70180400c02014491, 0x1c060100300805004490, 0x70180400c020144a1, 0x1c0601003008050044a0, 0x70180400c020144b1, 0x1c0601003008050044b0, 0x70140400c020184c1, 0x1c0501003008060044c0, 0x1c05010030084d2, 0x70140400c020044d1, 0x70140400c020184d1, 0x1c0501003008060044d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_3 : ∀ m ∈ g1_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_3 all_nil (by decide +kernel)

def g1_4 : List (ℕ × List ℕ) := decodeGroup [0x70140400c020184e1, 0x1c0501003008060044e0, 0x1c05010030084f2, 0x70140400c020044f1, 0x70140400c020184f1, 0x1c0501003008060044f0, 0x60140400c0201c501, 0x18050100300807004500, 0x60140400c0201c511, 0x18050100300807004510, 0x60140400c0201c521, 0x18050100300807004520]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_4 : ∀ m ∈ g1_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_4 all_nil (by decide +kernel)

def g1_5 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c531, 0x18050100300807004530, 0x1c060140400403008010, 0x70180501001008081, 0x7018050100100c081, 0x1c060140400403008080, 0x7018050100100c091, 0x1c060140400403008090, 0x701805010010080a1, 0x1c0601404004030080a0, 0x1c0601403004040080b0, 0x70180500c010080c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_5 : ∀ m ∈ g1_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_5 all_nil (by decide +kernel)

def g1_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403004040080c0, 0x1c0601403004040080d0, 0x70180500c010080e1, 0x1c0601403004040080e0, 0x1c0601003004050080f0, 0x1c060100300405008100, 0x1c060100300405008120, 0x1c050100300406008130, 0x1c050100300406008140, 0x1c050100300406008160, 0x18050100300407008170, 0x18050100300407008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_6 : ∀ m ∈ g1_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_6 all_nil (by decide +kernel)

def g1_7 : List (ℕ × List ℕ) := decodeGroup [0x180501003004070081a0, 0x701805008010101b1, 0x1c06014020040400c1b0, 0x1c06014020040400c1c0, 0x1c06014020040400c1d0, 0x701805008010101e1, 0x1c06014020040400c1e0, 0x701804008010141f1, 0x1c06010020040500c1f0, 0x1c06010020040500c200, 0x1c06010020040500c210, 0x70180400801014221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_7 : ∀ m ∈ g1_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_7 all_nil (by decide +kernel)

def g1_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020040500c220, 0x1c05010020040600c230, 0x70140400801018241, 0x1c05010020040600c240, 0x70140400801018251, 0x1c05010020040600c250, 0x1c05010020040600c260, 0x6014040080101c271, 0x1805010020040700c270, 0x1805010020040700c280, 0x1805010020040700c290, 0x6014040080101c2a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_8 : ∀ m ∈ g1_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_8 all_nil (by decide +kernel)

def g1_9 : List (ℕ × List ℕ) := decodeGroup [0x1805010020040700c2a0, 0x1c0600c02004050102b0, 0x1c0600c02004050102c0, 0x1c0600c02004050102d0, 0x1c0600c02004050102e0, 0x1c0500c02004060102f0, 0x1c0500c0200406010300, 0x1c0500c0200406010310, 0x1c0500c0200406010320, 0x180500c0200407010330, 0x180500c0200407010340, 0x180500c0200407010350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_9 : ∀ m ∈ g1_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_9 all_nil (by decide +kernel)

def g1_10 : List (ℕ × List ℕ) := decodeGroup [0x180500c0200407010360, 0x1c0400c0200406014370, 0x1c0400c0200406014380, 0x1c0400c0200406014390, 0x1c0400c02004060143a0, 0x601003008010143b1, 0x180400c02004070143b0, 0x180400c02004070143c0, 0x601003008010143d1, 0x180400c02004070143d0, 0x180400c02004070143e0, 0x140400c02004070183f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_10 : ∀ m ∈ g1_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_10 all_nil (by decide +kernel)

def g1_11 : List (ℕ × List ℕ) := decodeGroup [0x140400c0200407018400, 0x140400c0200407018410, 0x140400c0200407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_11 : ∀ m ∈ g1_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_11 all_nil (by decide +kernel)

def g1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008012]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1 : ∀ m ∈ g1, Dead 8 m.1 m.2 :=
  dead_group (g1_1 ++ (g1_2 ++ (g1_3 ++ (g1_4 ++ (g1_5 ++ (g1_6 ++ (g1_7 ++ (g1_8 ++ (g1_9 ++ (g1_10 ++ g1_11)))))))))) 6 8 g1 (all_append d1_1 (all_append d1_2 (all_append d1_3 (all_append d1_4 (all_append d1_5 (all_append d1_6 (all_append d1_7 (all_append d1_8 (all_append d1_9 (all_append d1_10 d1_11)))))))))) (by decide +kernel)

def g2_1 : List (ℕ × List ℕ) := decodeGroup [0x701805010030200a1, 0x701805010030080a1, 0x1c060140400c020200a0, 0x70180501003008431, 0x1c060140400c02020430, 0x70180501002020091, 0x7018050100200c091, 0x1c060140400803020090, 0x7018050100200c431, 0x1c060140400803020430, 0x70180500c02010541, 0x1c060140300804020540]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_1 : ∀ m ∈ g2_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_1 all_nil (by decide +kernel)

def g2_2 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010551, 0x1c060140300804020550, 0x70180500c02010561, 0x1c060140300804020560, 0x70180500c02010571, 0x1c060140300804020570, 0x70180400c02014581, 0x1c060100300805020580, 0x70180400c02014591, 0x1c060100300805020590, 0x70180400c020145a1, 0x1c0601003008050205a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_2 : ∀ m ∈ g2_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_2 all_nil (by decide +kernel)

def g2_3 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020145b1, 0x1c0601003008050205b0, 0x70140400c020185c1, 0x1c0501003008060205c0, 0x70140400c020185d1, 0x1c0501003008060205d0, 0x70140400c020185e1, 0x1c0501003008060205e0, 0x70140400c020185f1, 0x1c0501003008060205f0, 0x60140400c0201c601, 0x18050100300807020600]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_3 : ∀ m ∈ g2_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_3 all_nil (by decide +kernel)

def g2_4 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c611, 0x18050100300807020610, 0x60140400c0201c621, 0x18050100300807020620, 0x60140400c0201c631, 0x18050100300807020630, 0x1c060140402003008080, 0x70180500c080080c1, 0x1c0601403020040080c0, 0x70180500c080080e1, 0x1c0601403020040080e0, 0x1c060100302005008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_4 : ∀ m ∈ g2_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_4 all_nil (by decide +kernel)

def g2_5 : List (ℕ × List ℕ) := decodeGroup [0x1c060100302005008120, 0x18050100302007008180, 0x180501003020070081a0, 0x1c06014020200400c1c0, 0x1c06010020200500c200, 0x70140400808018241, 0x1c05010020200600c240, 0x1805010020200700c280, 0x1c0600c02020050102b0, 0x1c0600c02020050102c0, 0x1c0500c0202006010300, 0x1c0500c0202006010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_5 : ∀ m ∈ g2_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_5 all_nil (by decide +kernel)

def g2_6 : List (ℕ × List ℕ) := decodeGroup [0x180500c0202007010330, 0x180500c0202007010340, 0x1c0400c0202006014380, 0x1c0400c0202006014390, 0x601003008080143b1, 0x180400c02020070143b0, 0x180400c02020070143c0, 0x140400c0202007018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2_6 : ∀ m ∈ g2_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g2_6 all_nil (by decide +kernel)

def g2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008082]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d2 : ∀ m ∈ g2, Dead 8 m.1 m.2 :=
  dead_group (g2_1 ++ (g2_2 ++ (g2_3 ++ (g2_4 ++ (g2_5 ++ g2_6))))) 6 8 g2 (all_append d2_1 (all_append d2_2 (all_append d2_3 (all_append d2_4 (all_append d2_5 d2_6))))) (by decide +kernel)

def g3_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008431, 0x1c060140400c02024430, 0x70180501003024011, 0x70180501003008011, 0x1c060140400c02024010, 0x7018050100200c431, 0x1c060140400803024430, 0x70180501002024081, 0x7018050100200c081, 0x1c060140400803024080, 0x70180500c02010641, 0x1c060140300804024640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_1 : ∀ m ∈ g3_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_1 all_nil (by decide +kernel)

def g3_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403008652, 0x70180500c02024651, 0x70180500c02010651, 0x1c060140300804024650, 0x70180500c02010661, 0x1c060140300804024660, 0x1c0601403008672, 0x70180500c02024671, 0x70180500c02010671, 0x1c060140300804024670, 0x70180400c02014681, 0x1c060100300805024680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_2 : ∀ m ∈ g3_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_2 all_nil (by decide +kernel)

def g3_3 : List (ℕ × List ℕ) := decodeGroup [0x70180400c02014691, 0x1c060100300805024690, 0x70180400c020146a1, 0x1c0601003008050246a0, 0x70180400c020146b1, 0x1c0601003008050246b0, 0x70140400c020186c1, 0x1c0501003008060246c0, 0x70140400c020186d1, 0x1c0501003008060246d0, 0x70140400c020186e1, 0x1c0501003008060246e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_3 : ∀ m ∈ g3_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_3 all_nil (by decide +kernel)

def g3_4 : List (ℕ × List ℕ) := decodeGroup [0x70140400c020186f1, 0x1c0501003008060246f0, 0x60140400c0201c701, 0x18050100300807024700, 0x60140400c0201c711, 0x18050100300807024710, 0x60140400c0201c721, 0x18050100300807024720, 0x60140400c0201c731, 0x18050100300807024730, 0x70180501009008081, 0x1c060140402403008080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_4 : ∀ m ∈ g3_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_4 all_nil (by decide +kernel)

def g3_5 : List (ℕ × List ℕ) := decodeGroup [0x1c060140402403008090, 0x1c06014040240a2, 0x701805010090080a1, 0x7018050100900c0a1, 0x1c0601404024030080a0, 0x70180500c090080c1, 0x1c0601403024040080c0, 0x70180500c090080e1, 0x1c0601403024040080e0, 0x1c0601003024050080f0, 0x1c060100302405008100, 0x1c060100302405008120]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_5 : ∀ m ∈ g3_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_5 all_nil (by decide +kernel)

def g3_6 : List (ℕ × List ℕ) := decodeGroup [0x1c050100302406008130, 0x1c050100302406008140, 0x1c050100302406008160, 0x18050100302407008170, 0x18050100302407008180, 0x180501003024070081a0, 0x701805008090101b1, 0x1c06014020240400c1b0, 0x1c06014020240400c1c0, 0x701805008090101e1, 0x1c06014020240400c1e0, 0x701804008090141f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_6 : ∀ m ∈ g3_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_6 all_nil (by decide +kernel)

def g3_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020240500c1f0, 0x1c06010020240500c200, 0x1c06010020240500c210, 0x70180400809014221, 0x1c06010020240500c220, 0x70140400809018241, 0x1c05010020240600c240, 0x70140400809018251, 0x1c05010020240600c250, 0x1c05010020240600c260, 0x6014040080901c271, 0x1805010020240700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_7 : ∀ m ∈ g3_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_7 all_nil (by decide +kernel)

def g3_8 : List (ℕ × List ℕ) := decodeGroup [0x1805010020240700c280, 0x1805010020240700c290, 0x6014040080901c2a1, 0x1805010020240700c2a0, 0x1c0600c02024050102b0, 0x1c0600c02024050102c0, 0x1c0600c02024050102d0, 0x1c0500c02024060102f0, 0x1c0500c0202406010300, 0x1c0500c0202406010310, 0x1c0500c0202406010320, 0x180500c0202407010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_8 : ∀ m ∈ g3_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_8 all_nil (by decide +kernel)

def g3_9 : List (ℕ × List ℕ) := decodeGroup [0x180500c0202407010340, 0x180500c0202407010350, 0x180500c0202407010360, 0x1c0400c0202406014370, 0x1c0400c0202406014380, 0x1c0400c0202406014390, 0x601003008090143b1, 0x180400c02024070143b0, 0x180400c02024070143c0, 0x601003008090143d1, 0x180400c02024070143d0, 0x180400c02024070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_9 : ∀ m ∈ g3_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_9 all_nil (by decide +kernel)

def g3_10 : List (ℕ × List ℕ) := decodeGroup [0x140400c02024070183f0, 0x140400c0202407018400, 0x140400c0202407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3_10 : ∀ m ∈ g3_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g3_10 all_nil (by decide +kernel)

def g3 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008092]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d3 : ∀ m ∈ g3, Dead 8 m.1 m.2 :=
  dead_group (g3_1 ++ (g3_2 ++ (g3_3 ++ (g3_4 ++ (g3_5 ++ (g3_6 ++ (g3_7 ++ (g3_8 ++ (g3_9 ++ g3_10))))))))) 6 8 g3 (all_append d3_1 (all_append d3_2 (all_append d3_3 (all_append d3_4 (all_append d3_5 (all_append d3_6 (all_append d3_7 (all_append d3_8 (all_append d3_9 d3_10))))))))) (by decide +kernel)

def g4_1 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008431, 0x1c060140400c02028430, 0x70180501003028081, 0x70180501003008081, 0x1c060140400c02028080, 0x7018050100200c431, 0x1c060140400803028430, 0x70180501002028011, 0x7018050100200c011, 0x1c060140400803028010, 0x70180500c02010741, 0x1c060140300804028740]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_1 : ∀ m ∈ g4_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_1 all_nil (by decide +kernel)

def g4_2 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02010751, 0x1c060140300804028750, 0x70180500c02010761, 0x1c060140300804028760, 0x70180500c02010771, 0x1c060140300804028770, 0x70180400c02014781, 0x1c060100300805028780, 0x70180400c02014791, 0x1c060100300805028790, 0x70180400c020147a1, 0x1c0601003008050287a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_2 : ∀ m ∈ g4_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_2 all_nil (by decide +kernel)

def g4_3 : List (ℕ × List ℕ) := decodeGroup [0x70180400c020147b1, 0x1c0601003008050287b0, 0x70140400c020187c1, 0x1c0501003008060287c0, 0x70140400c020187d1, 0x1c0501003008060287d0, 0x70140400c020187e1, 0x1c0501003008060287e0, 0x70140400c020187f1, 0x1c0501003008060287f0, 0x60140400c0201c801, 0x18050100300807028800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_3 : ∀ m ∈ g4_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_3 all_nil (by decide +kernel)

def g4_4 : List (ℕ × List ℕ) := decodeGroup [0x60140400c0201c811, 0x18050100300807028810, 0x60140400c0201c821, 0x18050100300807028820, 0x60140400c0201c831, 0x18050100300807028830, 0x7018050100a00c081, 0x1c060140402803008080, 0x1c0601404028030080a0, 0x70180500c0a0080c1, 0x1c0601403028040080c0, 0x70180500c0a0080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_4 : ∀ m ∈ g4_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_4 all_nil (by decide +kernel)

def g4_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403028040080e0, 0x1c060100302805008100, 0x1c060100302805008120, 0x18050100302807008180, 0x180501003028070081a0, 0x1c06014020280400c1c0, 0x1c06010020280500c200, 0x7014040080a018241, 0x1c05010020280600c240, 0x1805010020280700c280, 0x1c0600c02028050102b0, 0x1c0600c02028050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_5 : ∀ m ∈ g4_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_5 all_nil (by decide +kernel)

def g4_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0202806010300, 0x1c0500c0202806010310, 0x180500c0202807010330, 0x180500c0202807010340, 0x1c0400c0202806014380, 0x1c0400c0202806014390, 0x6010030080a0143b1, 0x180400c02028070143b0, 0x180400c02028070143c0, 0x140400c0202807018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4_6 : ∀ m ∈ g4_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g4_6 all_nil (by decide +kernel)

def g4 : List (ℕ × List ℕ) := decodeGroup [0x701805010030080a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d4 : ∀ m ∈ g4, Dead 8 m.1 m.2 :=
  dead_group (g4_1 ++ (g4_2 ++ (g4_3 ++ (g4_4 ++ (g4_5 ++ g4_6))))) 6 8 g4 (all_append d4_1 (all_append d4_2 (all_append d4_3 (all_append d4_4 (all_append d4_5 d4_6))))) (by decide +kernel)

def g5_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c04008431, 0x1c06014030100202c430, 0x70180500c0402c0d1, 0x70180500c040080d1, 0x1c06014030100202c0d0, 0x70180500c02010431, 0x1c06014030080402c430, 0x1c06014030080e2, 0x70180500c0202c0e1, 0x70180500c020100e1, 0x1c06014030080402c0e0, 0x7018050100200c441]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_1 : ∀ m ∈ g5_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_1 all_nil (by decide +kernel)

def g5_2 : List (ℕ × List ℕ) := decodeGroup [0x1c06014040080302c440, 0x7018050100200c841, 0x1c06014040080302c840, 0x7018050100200c641, 0x1c06014040080302c640, 0x7018050100200c851, 0x1c06014040080302c850, 0x70180301002014861, 0x1c0600c040080502c860, 0x70180301002014871, 0x1c0600c040080502c870, 0x70180301002014881]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_2 : ∀ m ∈ g5_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_2 all_nil (by decide +kernel)

def g5_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c040080502c880, 0x70180301002014891, 0x1c0600c040080502c890, 0x701403010020188a1, 0x1c0500c040080602c8a0, 0x701403010020188b1, 0x1c0500c040080602c8b0, 0x701403010020188c1, 0x1c0500c040080602c8c0, 0x701403010020188d1, 0x1c0500c040080602c8d0, 0x6014030100201c8e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_3 : ∀ m ∈ g5_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_3 all_nil (by decide +kernel)

def g5_4 : List (ℕ × List ℕ) := decodeGroup [0x180500c040080702c8e0, 0x6014030100201c8f1, 0x180500c040080702c8f0, 0x6014030100201c901, 0x180500c040080702c900, 0x6014030100201c911, 0x180500c040080702c910, 0x1c060140302c040080b0, 0x1c060140302c0c2, 0x70180500c0b0080c1, 0x70180500c0b0100c1, 0x1c060140302c040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_4 : ∀ m ∈ g5_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_4 all_nil (by decide +kernel)

def g5_5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0b0100d1, 0x1c060140302c040080d0, 0x70180500c0b0080e1, 0x1c060140302c040080e0, 0x1c060140402c03008080, 0x1c060140402c03008090, 0x1c060140402c030080a0, 0x1c0600c0402c050080f0, 0x1c0600c0402c05008100, 0x1c0600c0402c05008120, 0x1c0500c0402c06008130, 0x1c0500c0402c06008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_5 : ∀ m ∈ g5_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_5 all_nil (by decide +kernel)

def g5_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0402c06008160, 0x180500c0402c07008170, 0x180500c0402c07008180, 0x180500c0402c070081a0, 0x1c060140202c030101b0, 0x1c060140202c030101c0, 0x1c060140202c030101e0, 0x1c0600c0202c050102b0, 0x1c0600c0202c050102c0, 0x1c0600c0202c050102d0, 0x1c0600c0202c050102e0, 0x1c0500c0202c060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_6 : ∀ m ∈ g5_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_6 all_nil (by decide +kernel)

def g5_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0202c06010300, 0x1c0500c0202c06010310, 0x1c0500c0202c06010320, 0x180500c0202c07010330, 0x180500c0202c07010340, 0x180500c0202c07010350, 0x180500c0202c07010360, 0x7018040080b0141f1, 0x1c060100202c0500c1f0, 0x1c060100202c0500c200, 0x1c060100202c0500c210, 0x7018040080b014221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_7 : ∀ m ∈ g5_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_7 all_nil (by decide +kernel)

def g5_8 : List (ℕ × List ℕ) := decodeGroup [0x1c060100202c0500c220, 0x7014040080b018241, 0x1c050100202c0600c240, 0x7014040080b018251, 0x1c050100202c0600c250, 0x1c050100202c0600c260, 0x6014040080b01c271, 0x18050100202c0700c270, 0x18050100202c0700c280, 0x18050100202c0700c290, 0x6014040080b01c2a1, 0x18050100202c0700c2a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_8 : ∀ m ∈ g5_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_8 all_nil (by decide +kernel)

def g5_9 : List (ℕ × List ℕ) := decodeGroup [0x1c030100202c06014370, 0x1c030100202c06014380, 0x1c030100202c06014390, 0x1c030100202c060143a0, 0x600c040080b0143b1, 0x18030100202c070143b0, 0x18030100202c070143c0, 0x600c040080b0143d1, 0x18030100202c070143d0, 0x18030100202c070143e0, 0x14030100202c070183f0, 0x14030100202c07018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_9 : ∀ m ∈ g5_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_9 all_nil (by decide +kernel)

def g5_10 : List (ℕ × List ℕ) := decodeGroup [0x14030100202c07018410, 0x14030100202c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5_10 : ∀ m ∈ g5_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g5_10 all_nil (by decide +kernel)

def g5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d5 : ∀ m ∈ g5, Dead 8 m.1 m.2 :=
  dead_group (g5_1 ++ (g5_2 ++ (g5_3 ++ (g5_4 ++ (g5_5 ++ (g5_6 ++ (g5_7 ++ (g5_8 ++ (g5_9 ++ g5_10))))))))) 6 8 g5 (all_append d5_1 (all_append d5_2 (all_append d5_3 (all_append d5_4 (all_append d5_5 (all_append d5_6 (all_append d5_7 (all_append d5_8 (all_append d5_9 d5_10))))))))) (by decide +kernel)

def g6_1 : List (ℕ × List ℕ) := decodeGroup [0x1c06014030300e2, 0x1c06014030080e2, 0x70180500c020300e1, 0x70180500c02030431, 0x1c0601402030922, 0x70180500803030921, 0x70180500803030551, 0x1c0601402030932, 0x70180500803030931, 0x70180500803030761, 0x70180300805030941, 0x70180300805030951]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_1 : ∀ m ∈ g6_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_1 all_nil (by decide +kernel)

def g6_2 : List (ℕ × List ℕ) := decodeGroup [0x70180300805030961, 0x70180300805030971, 0x1c0500c02030982, 0x70140300806030981, 0x70140300806030991, 0x1c0500c020309a2, 0x701403008060309a1, 0x701403008060309b1, 0x180500c020309c2, 0x601403008070309c1, 0x601403008070309d1, 0x180500c020309e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_2 : ∀ m ∈ g6_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_2 all_nil (by decide +kernel)

def g6_3 : List (ℕ × List ℕ) := decodeGroup [0x601403008070309e1, 0x601403008070309f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6_3 : ∀ m ∈ g6_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g6_3 all_nil (by decide +kernel)

def g6 : List (ℕ × List ℕ) := decodeGroup [0x1c06014030080c3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d6 : ∀ m ∈ g6, Dead 8 m.1 m.2 :=
  dead_group (g6_1 ++ (g6_2 ++ g6_3)) 6 8 g6 (all_append d6_1 (all_append d6_2 d6_3)) (by decide +kernel)

def g7_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040300e1, 0x70180500c040080e1, 0x1c0601403010020300e0, 0x70180500c04008431, 0x1c060140301002030430, 0x70180500c020300d1, 0x70180500c020100d1, 0x1c0601403008040300d0, 0x70180500c02030431, 0x70180500c02010431, 0x1c060140300804030430, 0x1c0601404008922]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_1 : ∀ m ∈ g7_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_1 all_nil (by decide +kernel)

def g7_2 : List (ℕ × List ℕ) := decodeGroup [0x70180501002030921, 0x7018050100200c921, 0x1c060140400803030920, 0x7018050100200c551, 0x1c060140400803030550, 0x1c0601404008932, 0x70180501002030931, 0x7018050100200c931, 0x1c060140400803030930, 0x7018050100200c761, 0x1c060140400803030760, 0x70180301002014941]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_2 : ∀ m ∈ g7_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_2 all_nil (by decide +kernel)

def g7_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c0400805030940, 0x70180301002014951, 0x1c0600c0400805030950, 0x70180301002014961, 0x1c0600c0400805030960, 0x70180301002014971, 0x1c0600c0400805030970, 0x1c0500c04008982, 0x70140301002030981, 0x70140301002018981, 0x1c0500c0400806030980, 0x70140301002018991]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_3 : ∀ m ∈ g7_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_3 all_nil (by decide +kernel)

def g7_4 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0400806030990, 0x1c0500c040089a2, 0x701403010020309a1, 0x701403010020189a1, 0x1c0500c04008060309a0, 0x701403010020189b1, 0x1c0500c04008060309b0, 0x180500c040089c2, 0x601403010020309c1, 0x6014030100201c9c1, 0x180500c04008070309c0, 0x6014030100201c9d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_4 : ∀ m ∈ g7_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_4 all_nil (by decide +kernel)

def g7_5 : List (ℕ × List ℕ) := decodeGroup [0x180500c04008070309d0, 0x180500c040089e2, 0x601403010020309e1, 0x6014030100201c9e1, 0x180500c04008070309e0, 0x6014030100201c9f1, 0x180500c04008070309f0, 0x70180500c0c0080c1, 0x1c0601403030040080c0, 0x7018030080c0142c1, 0x1c0600c02030050102c0, 0x7014030080c018301]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_5 : ∀ m ∈ g7_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_5 all_nil (by decide +kernel)

def g7_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0203006010300, 0x6014030080c01c341, 0x180500c0203007010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7_6 : ∀ m ∈ g7_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g7_6 all_nil (by decide +kernel)

def g7 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d7 : ∀ m ∈ g7, Dead 8 m.1 m.2 :=
  dead_group (g7_1 ++ (g7_2 ++ (g7_3 ++ (g7_4 ++ (g7_5 ++ g7_6))))) 6 8 g7 (all_append d7_1 (all_append d7_2 (all_append d7_3 (all_append d7_4 (all_append d7_5 d7_6))))) (by decide +kernel)

def g8_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c04008431, 0x1c060140301002034430, 0x70180500c040340b1, 0x70180500c040080b1, 0x1c0601403010020340b0, 0x70180500c02010431, 0x1c060140300804034430, 0x1c06014030080c2, 0x70180500c020340c1, 0x70180500c020100c1, 0x1c0601403008040340c0, 0x7018050100200c461]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_1 : ∀ m ∈ g8_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_1 all_nil (by decide +kernel)

def g8_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060140400803034460, 0x7018050100200ca01, 0x1c060140400803034a00, 0x7018050100200c661, 0x1c060140400803034660, 0x7018050100200ca11, 0x1c060140400803034a10, 0x70180301002014a21, 0x1c0600c0400805034a20, 0x70180301002014a31, 0x1c0600c0400805034a30, 0x70180301002014a41]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_2 : ∀ m ∈ g8_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_2 all_nil (by decide +kernel)

def g8_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c0400805034a40, 0x70180301002014a51, 0x1c0600c0400805034a50, 0x70140301002018a61, 0x1c0500c0400806034a60, 0x70140301002018a71, 0x1c0500c0400806034a70, 0x70140301002018a81, 0x1c0500c0400806034a80, 0x70140301002018a91, 0x1c0500c0400806034a90, 0x6014030100201caa1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_3 : ∀ m ∈ g8_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_3 all_nil (by decide +kernel)

def g8_4 : List (ℕ × List ℕ) := decodeGroup [0x180500c0400807034aa0, 0x6014030100201cab1, 0x180500c0400807034ab0, 0x6014030100201cac1, 0x180500c0400807034ac0, 0x6014030100201cad1, 0x180500c0400807034ad0, 0x70180500c0d0080c1, 0x1c0601403034040080c0, 0x1c0601403034040080d0, 0x1c06014030340e2, 0x70180500c0d0080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_4 : ∀ m ∈ g8_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_4 all_nil (by decide +kernel)

def g8_5 : List (ℕ × List ℕ) := decodeGroup [0x70180500c0d0100e1, 0x1c0601403034040080e0, 0x1c060140403403008080, 0x1c060140403403008090, 0x1c0601404034030080a0, 0x1c0600c04034050080f0, 0x1c0600c0403405008100, 0x1c0600c0403405008120, 0x1c0500c0403406008130, 0x7014030100d018141, 0x1c0500c0403406008140, 0x1c0500c0403406008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_5 : ∀ m ∈ g8_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_5 all_nil (by decide +kernel)

def g8_6 : List (ℕ × List ℕ) := decodeGroup [0x180500c0403407008170, 0x180500c0403407008180, 0x180500c04034070081a0, 0x1c0601402034030101b0, 0x1c0601402034030101c0, 0x1c0601402034030101e0, 0x1c0600c02034050102b0, 0x1c0600c02034050102c0, 0x1c0600c02034050102d0, 0x1c0600c02034050102e0, 0x1c0500c02034060102f0, 0x1c0500c0203406010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_6 : ∀ m ∈ g8_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_6 all_nil (by decide +kernel)

def g8_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0203406010310, 0x1c0500c0203406010320, 0x180500c0203407010330, 0x180500c0203407010340, 0x180500c0203407010350, 0x180500c0203407010360, 0x7018040080d0141f1, 0x1c06010020340500c1f0, 0x1c06010020340500c200, 0x1c06010020340500c210, 0x7018040080d014221, 0x1c06010020340500c220]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_7 : ∀ m ∈ g8_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_7 all_nil (by decide +kernel)

def g8_8 : List (ℕ × List ℕ) := decodeGroup [0x7014040080d018241, 0x1c05010020340600c240, 0x7014040080d018251, 0x1c05010020340600c250, 0x1c05010020340600c260, 0x6014040080d01c271, 0x1805010020340700c270, 0x1805010020340700c280, 0x1805010020340700c290, 0x6014040080d01c2a1, 0x1805010020340700c2a0, 0x1c030100203406014370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_8 : ∀ m ∈ g8_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_8 all_nil (by decide +kernel)

def g8_9 : List (ℕ × List ℕ) := decodeGroup [0x1c030100203406014380, 0x1c030100203406014390, 0x600c040080d0143b1, 0x180301002034070143b0, 0x180301002034070143c0, 0x600c040080d0143d1, 0x180301002034070143d0, 0x180301002034070143e0, 0x140301002034070183f0, 0x14030100203407018400, 0x14030100203407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8_9 : ∀ m ∈ g8_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g8_9 all_nil (by decide +kernel)

def g8 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d8 : ∀ m ∈ g8, Dead 8 m.1 m.2 :=
  dead_group (g8_1 ++ (g8_2 ++ (g8_3 ++ (g8_4 ++ (g8_5 ++ (g8_6 ++ (g8_7 ++ (g8_8 ++ g8_9)))))))) 6 8 g8 (all_append d8_1 (all_append d8_2 (all_append d8_3 (all_append d8_4 (all_append d8_5 (all_append d8_6 (all_append d8_7 (all_append d8_8 d8_9)))))))) (by decide +kernel)

def g9_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c02038431, 0x1c06014030380c2, 0x1c06014030080c2, 0x70180500c020380c1, 0x70180500803038741, 0x70180500803038ae1, 0x70180500803038571, 0x70180500803038af1, 0x70180300805038b01, 0x70180300805038b11, 0x70180300805038b21, 0x70180300805038b31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_1 : ∀ m ∈ g9_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_1 all_nil (by decide +kernel)

def g9_2 : List (ℕ × List ℕ) := decodeGroup [0x70140300806038b41, 0x70140300806038b51, 0x70140300806038b61, 0x70140300806038b71, 0x60140300807038b81, 0x60140300807038b91, 0x60140300807038ba1, 0x60140300807038bb1, 0x7018020380500c201]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9_2 : ∀ m ∈ g9_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g9_2 all_nil (by decide +kernel)

def g9 : List (ℕ × List ℕ) := decodeGroup [0x1c06014030080e3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d9 : ∀ m ∈ g9, Dead 8 m.1 m.2 :=
  dead_group (g9_1 ++ g9_2) 6 8 g9 (all_append d9_1 d9_2) (by decide +kernel)

def g10_1 : List (ℕ × List ℕ) := decodeGroup [0x70180500c04008431, 0x1c060140301002038430, 0x70180500c040380c1, 0x70180500c040080c1, 0x1c0601403010020380c0, 0x70180500c02038431, 0x70180500c02010431, 0x1c060140300804038430, 0x70180500c020380b1, 0x70180500c020100b1, 0x1c0601403008040380b0, 0x7018050100200c741]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_1 : ∀ m ∈ g10_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_1 all_nil (by decide +kernel)

def g10_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060140400803038740, 0x7018050100200cae1, 0x1c060140400803038ae0, 0x7018050100200c571, 0x1c060140400803038570, 0x7018050100200caf1, 0x1c060140400803038af0, 0x70180301002014b01, 0x1c0600c0400805038b00, 0x70180301002014b11, 0x1c0600c0400805038b10, 0x70180301002014b21]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_2 : ∀ m ∈ g10_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_2 all_nil (by decide +kernel)

def g10_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c0400805038b20, 0x70180301002014b31, 0x1c0600c0400805038b30, 0x70140301002018b41, 0x1c0500c0400806038b40, 0x70140301002018b51, 0x1c0500c0400806038b50, 0x70140301002018b61, 0x1c0500c0400806038b60, 0x70140301002018b71, 0x1c0500c0400806038b70, 0x6014030100201cb81]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_3 : ∀ m ∈ g10_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_3 all_nil (by decide +kernel)

def g10_4 : List (ℕ × List ℕ) := decodeGroup [0x180500c0400807038b80, 0x6014030100201cb91, 0x180500c0400807038b90, 0x6014030100201cba1, 0x180500c0400807038ba0, 0x6014030100201cbb1, 0x180500c0400807038bb0, 0x1c06014030380c2, 0x70180500c0e0080c1, 0x70180500c0e0100c1, 0x1c0601403038040080c0, 0x70180500c0e0080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_4 : ∀ m ∈ g10_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_4 all_nil (by decide +kernel)

def g10_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0601403038040080e0, 0x7018050080e00c1c1, 0x1c0601402038030101c0, 0x7018030080e0142c1, 0x1c0600c02038050102c0, 0x7014030080e018301, 0x1c0500c0203806010300, 0x6014030080e01c341, 0x180500c0203807010340, 0x1c06010020380500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10_5 : ∀ m ∈ g10_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g10_5 all_nil (by decide +kernel)

def g10 : List (ℕ × List ℕ) := decodeGroup [0x70180500c040080e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d10 : ∀ m ∈ g10, Dead 8 m.1 m.2 :=
  dead_group (g10_1 ++ (g10_2 ++ (g10_3 ++ (g10_4 ++ g10_5)))) 6 8 g10 (all_append d10_1 (all_append d10_2 (all_append d10_3 (all_append d10_4 d10_5)))) (by decide +kernel)

def g11_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008431, 0x1c06010030140203c430, 0x70180400c0503c111, 0x70180400c05008111, 0x1c06010030140203c110, 0x70180400c02014431, 0x1c06010030080503c430, 0x70180400c0203c121, 0x70180400c02014121, 0x1c06010030080503c120, 0x7018040140200c481, 0x1c06010050080303c480]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_1 : ∀ m ∈ g11_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_1 all_nil (by decide +kernel)

def g11_2 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200cbc1, 0x1c06010050080303cbc0, 0x7018040140200c681, 0x1c06010050080303c680, 0x7018040140200cbd1, 0x1c06010050080303cbd0, 0x70180301402010861, 0x1c0600c050080403c860, 0x1c0600c05008be2, 0x7018030140203cbe1, 0x70180301402010be1, 0x1c0600c050080403cbe0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_2 : ∀ m ∈ g11_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_2 all_nil (by decide +kernel)

def g11_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010a21, 0x1c0600c050080403ca20, 0x1c0600c05008bf2, 0x7018030140203cbf1, 0x70180301402010bf1, 0x1c0600c050080403cbf0, 0x70100301402018c01, 0x1c0400c050080603cc00, 0x70100301402018c11, 0x1c0400c050080603cc10, 0x70100301402018c21, 0x1c0400c050080603cc20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_3 : ∀ m ∈ g11_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_3 all_nil (by decide +kernel)

def g11_4 : List (ℕ × List ℕ) := decodeGroup [0x70100301402018c31, 0x1c0400c050080603cc30, 0x6010030140201cc41, 0x180400c050080703cc40, 0x6010030140201cc51, 0x180400c050080703cc50, 0x6010030140201cc61, 0x180400c050080703cc60, 0x6010030140201cc71, 0x180400c050080703cc70, 0x1c060100303c050080f0, 0x1c060100303c102]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_4 : ∀ m ∈ g11_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_4 all_nil (by decide +kernel)

def g11_5 : List (ℕ × List ℕ) := decodeGroup [0x70180400c0f008101, 0x70180400c0f014101, 0x1c060100303c05008100, 0x70180400c0f008121, 0x1c060100303c05008120, 0x1c060100503c03008080, 0x1c060100503c030080a0, 0x7018030140f0080c1, 0x1c0600c0503c040080c0, 0x7018030140f0080e1, 0x1c0600c0503c040080e0, 0x1c0400c0503c06008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_5 : ∀ m ∈ g11_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_5 all_nil (by decide +kernel)

def g11_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0503c06008160, 0x180400c0503c07008180, 0x180400c0503c070081a0, 0x7018040080f0141f1, 0x1c060100203c030141f0, 0x1c060100203c03014200, 0x7018040080f014221, 0x1c060100203c03014220, 0x1c060100203c03014210, 0x1c0600c0203c040142b0, 0x1c0600c0203c040142c0, 0x1c0600c0203c040142d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_6 : ∀ m ∈ g11_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_6 all_nil (by decide +kernel)

def g11_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0203c06014370, 0x1c0400c0203c06014380, 0x1c0400c0203c06014390, 0x6010030080f0143b1, 0x180400c0203c070143b0, 0x180400c0203c070143c0, 0x6010030080f0143d1, 0x180400c0203c070143d0, 0x180400c0203c070143e0, 0x1c060140203c0400c1b0, 0x1c060140203c0400c1c0, 0x1c060140203c0400c1e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_7 : ∀ m ∈ g11_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_7 all_nil (by decide +kernel)

def g11_8 : List (ℕ × List ℕ) := decodeGroup [0x7010050080f018241, 0x1c040140203c0600c240, 0x7010050080f018251, 0x1c040140203c0600c250, 0x1c040140203c0600c260, 0x6010050080f01c271, 0x18040140203c0700c270, 0x18040140203c0700c280, 0x18040140203c0700c290, 0x6010050080f01c2a1, 0x18040140203c0700c2a0, 0x1c030140203c060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_8 : ∀ m ∈ g11_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_8 all_nil (by decide +kernel)

def g11_9 : List (ℕ × List ℕ) := decodeGroup [0x1c030140203c06010300, 0x1c030140203c06010310, 0x1c030140203c06010320, 0x18030140203c07010330, 0x18030140203c07010340, 0x18030140203c07010350, 0x18030140203c07010360, 0x10030140203c070183f0, 0x10030140203c07018400, 0x10030140203c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11_9 : ∀ m ∈ g11_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g11_9 all_nil (by decide +kernel)

def g11 : List (ℕ × List ℕ) := decodeGroup [0x70180400c050080f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d11 : ∀ m ∈ g11, Dead 8 m.1 m.2 :=
  dead_group (g11_1 ++ (g11_2 ++ (g11_3 ++ (g11_4 ++ (g11_5 ++ (g11_6 ++ (g11_7 ++ (g11_8 ++ g11_9)))))))) 6 8 g11 (all_append d11_1 (all_append d11_2 (all_append d11_3 (all_append d11_4 (all_append d11_5 (all_append d11_6 (all_append d11_7 (all_append d11_8 d11_9)))))))) (by decide +kernel)

def g12_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05040121, 0x70180400c05008121, 0x1c060100301402040120, 0x70180400c05008431, 0x1c060100301402040430, 0x70180400c02040111, 0x70180400c02014111, 0x1c060100300805040110, 0x70180400c02014431, 0x1c060100300805040430, 0x1c0601005008c82, 0x70180401402040c81]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_1 : ∀ m ∈ g12_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_1 all_nil (by decide +kernel)

def g12_2 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200cc81, 0x1c060100500803040c80, 0x7018040140200c591, 0x1c060100500803040590, 0x1c0601005008c92, 0x70180401402040c91, 0x7018040140200cc91, 0x1c060100500803040c90, 0x7018040140200c7a1, 0x1c0601005008030407a0, 0x70180301402010ca1, 0x1c0600c0500804040ca0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_2 : ∀ m ∈ g12_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_2 all_nil (by decide +kernel)

def g12_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010951, 0x1c0600c0500804040950, 0x70180301402010cb1, 0x1c0600c0500804040cb0, 0x70180301402010b21, 0x1c0600c0500804040b20, 0x70100301402018cc1, 0x1c0400c0500806040cc0, 0x70100301402018cd1, 0x1c0400c0500806040cd0, 0x70100301402018ce1, 0x1c0400c0500806040ce0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_3 : ∀ m ∈ g12_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_3 all_nil (by decide +kernel)

def g12_4 : List (ℕ × List ℕ) := decodeGroup [0x70100301402018cf1, 0x1c0400c0500806040cf0, 0x180400c05008d02, 0x60100301402040d01, 0x6010030140201cd01, 0x180400c0500807040d00, 0x6010030140201cd11, 0x180400c0500807040d10, 0x180400c05008d22, 0x60100301402040d21, 0x6010030140201cd21, 0x180400c0500807040d20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_4 : ∀ m ∈ g12_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_4 all_nil (by decide +kernel)

def g12_5 : List (ℕ × List ℕ) := decodeGroup [0x6010030140201cd31, 0x180400c0500807040d30, 0x1c060100304005008100, 0x701803014100080c1, 0x1c0600c05040040080c0, 0x701803014100080e1, 0x1c0600c05040040080e0, 0x1c060100204003014200, 0x1c0600c02040040142c0, 0x1c0400c0204006014380, 0x180400c02040070143c0, 0x1c06014020400400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_5 : ∀ m ∈ g12_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_5 all_nil (by decide +kernel)

def g12_6 : List (ℕ × List ℕ) := decodeGroup [0x1c030140204006010300, 0x18030140204007010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12_6 : ∀ m ∈ g12_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g12_6 all_nil (by decide +kernel)

def g12 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008102]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d12 : ∀ m ∈ g12, Dead 8 m.1 m.2 :=
  dead_group (g12_1 ++ (g12_2 ++ (g12_3 ++ (g12_4 ++ (g12_5 ++ g12_6))))) 6 8 g12 (all_append d12_1 (all_append d12_2 (all_append d12_3 (all_append d12_4 (all_append d12_5 d12_6))))) (by decide +kernel)

def g13_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008431, 0x1c060100301402044430, 0x70180400c050440f1, 0x70180400c050080f1, 0x1c0601003014020440f0, 0x70180400c02014431, 0x1c060100300805044430, 0x70180400c02044101, 0x70180400c02014101, 0x1c060100300805044100, 0x7018040140200c4a1, 0x1c0601005008030444a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_1 : ∀ m ∈ g13_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_1 all_nil (by decide +kernel)

def g13_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0601005008d42, 0x70180401402044d41, 0x7018040140200cd41, 0x1c060100500803044d40, 0x7018040140200c6a1, 0x1c0601005008030446a0, 0x1c0601005008d52, 0x70180401402044d51, 0x7018040140200cd51, 0x1c060100500803044d50, 0x70180301402010881, 0x1c0600c0500804044880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_2 : ∀ m ∈ g13_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_2 all_nil (by decide +kernel)

def g13_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c05008d62, 0x70180301402044d61, 0x70180301402010d61, 0x1c0600c0500804044d60, 0x70180301402010a41, 0x1c0600c0500804044a40, 0x1c0600c05008d72, 0x70180301402044d71, 0x70180301402010d71, 0x1c0600c0500804044d70, 0x70100301402018d81, 0x1c0400c0500806044d80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_3 : ∀ m ∈ g13_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_3 all_nil (by decide +kernel)

def g13_4 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c05008d92, 0x70100301402044d91, 0x70100301402018d91, 0x1c0400c0500806044d90, 0x70100301402018da1, 0x1c0400c0500806044da0, 0x1c0400c05008db2, 0x70100301402044db1, 0x70100301402018db1, 0x1c0400c0500806044db0, 0x6010030140201cdc1, 0x180400c0500807044dc0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_4 : ∀ m ∈ g13_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_4 all_nil (by decide +kernel)

def g13_5 : List (ℕ × List ℕ) := decodeGroup [0x180400c05008dd2, 0x60100301402044dd1, 0x6010030140201cdd1, 0x180400c0500807044dd0, 0x6010030140201cde1, 0x180400c0500807044de0, 0x180400c05008df2, 0x60100301402044df1, 0x6010030140201cdf1, 0x180400c0500807044df0, 0x70180400c110140f1, 0x1c0601003044050080f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_5 : ∀ m ∈ g13_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_5 all_nil (by decide +kernel)

def g13_6 : List (ℕ × List ℕ) := decodeGroup [0x70180400c11008101, 0x1c060100304405008100, 0x1c060100304405008110, 0x1c0601003044122, 0x70180400c11008121, 0x70180400c11014121, 0x1c060100304405008120, 0x1c060100504403008010, 0x1c060100504403008080, 0x1c060100504403008090, 0x1c0601005044030080a0, 0x1c0600c05044040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_6 : ∀ m ∈ g13_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_6 all_nil (by decide +kernel)

def g13_7 : List (ℕ × List ℕ) := decodeGroup [0x701803014110080c1, 0x1c0600c05044040080c0, 0x1c0600c05044040080d0, 0x701803014110080e1, 0x1c0600c05044040080e0, 0x1c0400c0504406008130, 0x1c0400c0504406008140, 0x1c0400c0504406008150, 0x1c0400c0504406008160, 0x180400c0504407008170, 0x180400c0504407008180, 0x180400c0504407008190]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_7 : ∀ m ∈ g13_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_7 all_nil (by decide +kernel)

def g13_8 : List (ℕ × List ℕ) := decodeGroup [0x180400c05044070081a0, 0x701804008110141f1, 0x1c0601002044030141f0, 0x1c060100204403014200, 0x70180400811014221, 0x1c060100204403014220, 0x1c060100204403014210, 0x1c0600c02044040142b0, 0x1c0600c02044040142c0, 0x1c0600c02044040142e0, 0x1c0600c02044040142d0, 0x1c0400c0204406014370]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_8 : ∀ m ∈ g13_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_8 all_nil (by decide +kernel)

def g13_9 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c0204406014380, 0x1c0400c0204406014390, 0x1c0400c02044060143a0, 0x601003008110143b1, 0x180400c02044070143b0, 0x180400c02044070143c0, 0x601003008110143d1, 0x180400c02044070143d0, 0x180400c02044070143e0, 0x1c06014020440400c1b0, 0x1c06014020440400c1c0, 0x1c06014020440400c1d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_9 : ∀ m ∈ g13_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_9 all_nil (by decide +kernel)

def g13_10 : List (ℕ × List ℕ) := decodeGroup [0x1c06014020440400c1e0, 0x1c04014020440600c230, 0x70100500811018241, 0x1c04014020440600c240, 0x70100500811018251, 0x1c04014020440600c250, 0x1c04014020440600c260, 0x6010050081101c271, 0x1804014020440700c270, 0x1804014020440700c280, 0x1804014020440700c290, 0x6010050081101c2a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_10 : ∀ m ∈ g13_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_10 all_nil (by decide +kernel)

def g13_11 : List (ℕ × List ℕ) := decodeGroup [0x1804014020440700c2a0, 0x1c0301402044060102f0, 0x1c030140204406010300, 0x1c030140204406010310, 0x1c030140204406010320, 0x18030140204407010330, 0x18030140204407010340, 0x18030140204407010350, 0x18030140204407010360, 0x100301402044070183f0, 0x10030140204407018400, 0x10030140204407018410]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_11 : ∀ m ∈ g13_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_11 all_nil (by decide +kernel)

def g13_12 : List (ℕ × List ℕ) := decodeGroup [0x10030140204407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13_12 : ∀ m ∈ g13_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g13_12 all_nil (by decide +kernel)

def g13 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008112]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d13 : ∀ m ∈ g13, Dead 8 m.1 m.2 :=
  dead_group (g13_1 ++ (g13_2 ++ (g13_3 ++ (g13_4 ++ (g13_5 ++ (g13_6 ++ (g13_7 ++ (g13_8 ++ (g13_9 ++ (g13_10 ++ (g13_11 ++ g13_12))))))))))) 6 8 g13 (all_append d13_1 (all_append d13_2 (all_append d13_3 (all_append d13_4 (all_append d13_5 (all_append d13_6 (all_append d13_7 (all_append d13_8 (all_append d13_9 (all_append d13_10 (all_append d13_11 d13_12))))))))))) (by decide +kernel)

def g14_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008431, 0x1c060100301402048430, 0x70180400c05048101, 0x70180400c05008101, 0x1c060100301402048100, 0x70180400c02014431, 0x1c060100300805048430, 0x70180400c020480f1, 0x70180400c020140f1, 0x1c0601003008050480f0, 0x7018040140200c781, 0x1c060100500803048780]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_1 : ∀ m ∈ g14_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_1 all_nil (by decide +kernel)

def g14_2 : List (ℕ × List ℕ) := decodeGroup [0x7018040140200ce01, 0x1c060100500803048e00, 0x7018040140200c5b1, 0x1c0601005008030485b0, 0x7018040140200ce11, 0x1c060100500803048e10, 0x70180301402010b01, 0x1c0600c0500804048b00, 0x70180301402010e21, 0x1c0600c0500804048e20, 0x70180301402010971, 0x1c0600c0500804048970]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_2 : ∀ m ∈ g14_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_2 all_nil (by decide +kernel)

def g14_3 : List (ℕ × List ℕ) := decodeGroup [0x70180301402010e31, 0x1c0600c0500804048e30, 0x70100301402018e41, 0x1c0400c0500806048e40, 0x70100301402018e51, 0x1c0400c0500806048e50, 0x70100301402018e61, 0x1c0400c0500806048e60, 0x70100301402018e71, 0x1c0400c0500806048e70, 0x6010030140201ce81, 0x180400c0500807048e80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_3 : ∀ m ∈ g14_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_3 all_nil (by decide +kernel)

def g14_4 : List (ℕ × List ℕ) := decodeGroup [0x6010030140201ce91, 0x180400c0500807048e90, 0x6010030140201cea1, 0x180400c0500807048ea0, 0x6010030140201ceb1, 0x180400c0500807048eb0, 0x70180400c12014101, 0x1c060100304805008100, 0x1c060100304805008120, 0x701803014120080c1, 0x1c0600c05048040080c0, 0x701803014120080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_4 : ∀ m ∈ g14_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_4 all_nil (by decide +kernel)

def g14_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c05048040080e0, 0x1c060100204803014200, 0x1c0600c02048040142b0, 0x1c0600c02048040142c0, 0x1c0400c0204806014380, 0x180400c02048070143c0, 0x1c06014020480400c1c0, 0x1c030140204806010300, 0x18030140204807010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14_5 : ∀ m ∈ g14_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g14_5 all_nil (by decide +kernel)

def g14 : List (ℕ × List ℕ) := decodeGroup [0x70180400c05008122]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d14 : ∀ m ∈ g14, Dead 8 m.1 m.2 :=
  dead_group (g14_1 ++ (g14_2 ++ (g14_3 ++ (g14_4 ++ g14_5)))) 6 8 g14 (all_append d14_1 (all_append d14_2 (all_append d14_3 (all_append d14_4 d14_5)))) (by decide +kernel)

def g15_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008431, 0x1c05010030180204c430, 0x70140400c0604c151, 0x70140400c06008151, 0x1c05010030180204c150, 0x70140400c02018431, 0x1c05010030080604c430, 0x70140400c0204c161, 0x70140400c02018161, 0x1c05010030080604c160, 0x7014040180200c4c1, 0x1c05010060080304c4c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_1 : ∀ m ∈ g15_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_1 all_nil (by decide +kernel)

def g15_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0501006008ec2, 0x7014040180204cec1, 0x7014040180200cec1, 0x1c05010060080304cec0, 0x7014040180200c6c1, 0x1c05010060080304c6c0, 0x1c0501006008ed2, 0x7014040180204ced1, 0x7014040180200ced1, 0x1c05010060080304ced0, 0x701403018020108a1, 0x1c0500c060080404c8a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_2 : ∀ m ∈ g15_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_2 all_nil (by decide +kernel)

def g15_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c06008ee2, 0x7014030180204cee1, 0x70140301802010ee1, 0x1c0500c060080404cee0, 0x70140301802010a61, 0x1c0500c060080404ca60, 0x1c0500c06008ef2, 0x7014030180204cef1, 0x70140301802010ef1, 0x1c0500c060080404cef0, 0x70100301802014c01, 0x1c0400c060080504cc00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_3 : ∀ m ∈ g15_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_3 all_nil (by decide +kernel)

def g15_4 : List (ℕ × List ℕ) := decodeGroup [0x70100301802014f01, 0x1c0400c060080504cf00, 0x70100301802014d81, 0x1c0400c060080504cd80, 0x70100301802014f11, 0x1c0400c060080504cf10, 0x5010030180201cf21, 0x140400c060080704cf20, 0x5010030180201cf31, 0x140400c060080704cf30, 0x5010030180201cf41, 0x140400c060080704cf40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_4 : ∀ m ∈ g15_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_4 all_nil (by decide +kernel)

def g15_5 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201cf51, 0x140400c060080704cf50, 0x1c050100304c06008130, 0x1c050100304c142, 0x70140400c13008141, 0x70140400c13018141, 0x1c050100304c06008140, 0x70140400c13008161, 0x1c050100304c06008160, 0x1c050100604c03008080, 0x1c050100604c030080a0, 0x701403018130080c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_5 : ∀ m ∈ g15_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_5 all_nil (by decide +kernel)

def g15_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0604c040080c0, 0x701403018130080e1, 0x1c0500c0604c040080e0, 0x1c0400c0604c050080f0, 0x1c0400c0604c05008100, 0x1c0400c0604c05008120, 0x140400c0604c07008170, 0x140400c0604c07008180, 0x140400c0604c070081a0, 0x70140400813018241, 0x1c050100204c03018240, 0x1c050100204c03018260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_6 : ∀ m ∈ g15_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_6 all_nil (by decide +kernel)

def g15_7 : List (ℕ × List ℕ) := decodeGroup [0x70140400813018251, 0x1c050100204c03018250, 0x701403008130102f1, 0x1c0500c0204c040182f0, 0x1c0500c0204c04018300, 0x1c0500c0204c04018320, 0x70140300813010311, 0x1c0500c0204c04018310, 0x1c0400c0204c05018370, 0x1c0400c0204c05018380, 0x1c0400c0204c05018390, 0x140400c0204c070183f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_7 : ∀ m ∈ g15_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_7 all_nil (by decide +kernel)

def g15_8 : List (ℕ × List ℕ) := decodeGroup [0x140400c0204c07018400, 0x140400c0204c07018420, 0x1c050180204c0400c1b0, 0x1c050180204c0400c1c0, 0x1c050180204c0400c1e0, 0x701006008130141f1, 0x1c040180204c0500c1f0, 0x1c040180204c0500c200, 0x1c040180204c0500c210, 0x70100600813014221, 0x1c040180204c0500c220, 0x5010060081301c271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_8 : ∀ m ∈ g15_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_8 all_nil (by decide +kernel)

def g15_9 : List (ℕ × List ℕ) := decodeGroup [0x14040180204c0700c270, 0x14040180204c0700c280, 0x14040180204c0700c290, 0x5010060081301c2a1, 0x14040180204c0700c2a0, 0x1c030180204c050102b0, 0x1c030180204c050102c0, 0x1c030180204c050102d0, 0x14030180204c07010330, 0x14030180204c07010340, 0x14030180204c07010350, 0x14030180204c07010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_9 : ∀ m ∈ g15_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_9 all_nil (by decide +kernel)

def g15_10 : List (ℕ × List ℕ) := decodeGroup [0x400c06008130143b1, 0x10030180204c070143b0, 0x10030180204c070143c0, 0x400c06008130143d1, 0x10030180204c070143d0, 0x10030180204c070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15_10 : ∀ m ∈ g15_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g15_10 all_nil (by decide +kernel)

def g15 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008132]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d15 : ∀ m ∈ g15, Dead 8 m.1 m.2 :=
  dead_group (g15_1 ++ (g15_2 ++ (g15_3 ++ (g15_4 ++ (g15_5 ++ (g15_6 ++ (g15_7 ++ (g15_8 ++ (g15_9 ++ g15_10))))))))) 6 8 g15 (all_append d15_1 (all_append d15_2 (all_append d15_3 (all_append d15_4 (all_append d15_5 (all_append d15_6 (all_append d15_7 (all_append d15_8 (all_append d15_9 d15_10))))))))) (by decide +kernel)

def g16_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06050161, 0x70140400c06008161, 0x1c050100301802050160, 0x70140400c06008431, 0x1c050100301802050430, 0x70140400c02050151, 0x70140400c02018151, 0x1c050100300806050150, 0x70140400c02018431, 0x1c050100300806050430, 0x7014040180200cf61, 0x1c050100600803050f60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_1 : ∀ m ∈ g16_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_1 all_nil (by decide +kernel)

def g16_2 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200c5d1, 0x1c0501006008030505d0, 0x7014040180200cf71, 0x1c050100600803050f70, 0x7014040180200c7e1, 0x1c0501006008030507e0, 0x70140301802010f81, 0x1c0500c0600804050f80, 0x70140301802010991, 0x1c0500c0600804050990, 0x70140301802010f91, 0x1c0500c0600804050f90]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_2 : ∀ m ∈ g16_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_2 all_nil (by decide +kernel)

def g16_3 : List (ℕ × List ℕ) := decodeGroup [0x70140301802010b61, 0x1c0500c0600804050b60, 0x70100301802014fa1, 0x1c0400c0600805050fa0, 0x70100301802014cd1, 0x1c0400c0600805050cd0, 0x70100301802014fb1, 0x1c0400c0600805050fb0, 0x70100301802014e61, 0x1c0400c0600805050e60, 0x5010030180201cfc1, 0x140400c0600807050fc0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_3 : ∀ m ∈ g16_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_3 all_nil (by decide +kernel)

def g16_4 : List (ℕ × List ℕ) := decodeGroup [0x5010030180201cfd1, 0x140400c0600807050fd0, 0x5010030180201cfe1, 0x140400c0600807050fe0, 0x5010030180201cff1, 0x140400c0600807050ff0, 0x1c050100305006008140, 0x1c050100605003008080, 0x1c0501006050030080a0, 0x1c0500c060500c2, 0x701403018140080c1, 0x701403018140100c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_4 : ∀ m ∈ g16_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_4 all_nil (by decide +kernel)

def g16_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c06050040080c0, 0x701403018140080e1, 0x1c0500c06050040080e0, 0x1c0400c0605005008100, 0x1c0400c0605005008120, 0x140400c0605007008180, 0x140400c06050070081a0, 0x1c0501002050242, 0x70140400814018241, 0x7014040081400c241, 0x1c050100205003018240, 0x70140400814018251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_5 : ∀ m ∈ g16_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_5 all_nil (by decide +kernel)

def g16_6 : List (ℕ × List ℕ) := decodeGroup [0x1c050100205003018250, 0x1c0500c0205004018300, 0x1c0500c0205004018310, 0x1c0400c0205005018380, 0x70100300814014391, 0x1c0400c0205005018390, 0x140400c0205007018400, 0x5010030081401c421, 0x140400c0205007018420, 0x1c05018020500400c1b0, 0x1c05018020500400c1c0, 0x1c05018020500400c1e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_6 : ∀ m ∈ g16_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_6 all_nil (by decide +kernel)

def g16_7 : List (ℕ × List ℕ) := decodeGroup [0x701006008140141f1, 0x1c04018020500500c1f0, 0x1c04018020500500c200, 0x70100600814014221, 0x1c04018020500500c220, 0x5010060081401c271, 0x1404018020500700c270, 0x1404018020500700c280, 0x5010060081401c2a1, 0x1404018020500700c2a0, 0x1c0301802050050102b0, 0x1c0301802050050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_7 : ∀ m ∈ g16_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_7 all_nil (by decide +kernel)

def g16_8 : List (ℕ × List ℕ) := decodeGroup [0x14030180205007010330, 0x14030180205007010340, 0x14030180205007010350, 0x400c06008140143b1, 0x100301802050070143b0, 0x100301802050070143c0, 0x400c06008140143d1, 0x100301802050070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16_8 : ∀ m ∈ g16_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g16_8 all_nil (by decide +kernel)

def g16 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008142]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d16 : ∀ m ∈ g16, Dead 8 m.1 m.2 :=
  dead_group (g16_1 ++ (g16_2 ++ (g16_3 ++ (g16_4 ++ (g16_5 ++ (g16_6 ++ (g16_7 ++ g16_8))))))) 6 8 g16 (all_append d16_1 (all_append d16_2 (all_append d16_3 (all_append d16_4 (all_append d16_5 (all_append d16_6 (all_append d16_7 d16_8))))))) (by decide +kernel)

def g17_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008431, 0x1c050100301802054430, 0x70140400c06054131, 0x70140400c06008131, 0x1c050100301802054130, 0x70140400c02018431, 0x1c050100300806054430, 0x70140400c02054141, 0x70140400c02018141, 0x1c050100300806054140, 0x7014040180200c4e1, 0x1c0501006008030544e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_1 : ∀ m ∈ g17_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_1 all_nil (by decide +kernel)

def g17_2 : List (ℕ × List ℕ) := decodeGroup [0x7014040180200d001, 0x1c050100600803055000, 0x7014040180200c6e1, 0x1c0501006008030546e0, 0x7014040180200d011, 0x1c050100600803055010, 0x701403018020108c1, 0x1c0500c06008040548c0, 0x1c0500c06009022, 0x70140301802055021, 0x70140301802011021, 0x1c0500c0600804055020]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_2 : ∀ m ∈ g17_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_2 all_nil (by decide +kernel)

def g17_3 : List (ℕ × List ℕ) := decodeGroup [0x70140301802010a81, 0x1c0500c0600804054a80, 0x1c0500c06009032, 0x70140301802055031, 0x70140301802011031, 0x1c0500c0600804055030, 0x70100301802014c21, 0x1c0400c0600805054c20, 0x70100301802015041, 0x1c0400c0600805055040, 0x70100301802014da1, 0x1c0400c0600805054da0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_3 : ∀ m ∈ g17_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_3 all_nil (by decide +kernel)

def g17_4 : List (ℕ × List ℕ) := decodeGroup [0x70100301802015051, 0x1c0400c0600805055050, 0x5010030180201d061, 0x140400c0600807055060, 0x5010030180201d071, 0x140400c0600807055070, 0x5010030180201d081, 0x140400c0600807055080, 0x5010030180201d091, 0x140400c0600807055090, 0x70140400c15018131, 0x1c050100305406008130]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_4 : ∀ m ∈ g17_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_4 all_nil (by decide +kernel)

def g17_5 : List (ℕ × List ℕ) := decodeGroup [0x70140400c15008141, 0x1c050100305406008140, 0x1c050100305406008150, 0x70140400c15008161, 0x70140400c15018161, 0x1c050100305406008160, 0x1c050100605403008010, 0x1c050100605403008080, 0x1c050100605403008090, 0x1c0501006054030080a0, 0x1c0500c06054040080b0, 0x1c0500c060540c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_5 : ∀ m ∈ g17_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_5 all_nil (by decide +kernel)

def g17_6 : List (ℕ × List ℕ) := decodeGroup [0x701403018150080c1, 0x701403018150100c1, 0x1c0500c06054040080c0, 0x701403018150100d1, 0x1c0500c06054040080d0, 0x701403018150080e1, 0x1c0500c06054040080e0, 0x1c0400c06054050080f0, 0x1c0400c0605405008100, 0x1c0400c0605405008120, 0x140400c0605407008170, 0x140400c0605407008180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_6 : ∀ m ∈ g17_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_6 all_nil (by decide +kernel)

def g17_7 : List (ℕ × List ℕ) := decodeGroup [0x140400c06054070081a0, 0x1c050100205403018230, 0x70140400815018241, 0x1c050100205403018240, 0x1c050100205403018260, 0x70140400815018251, 0x1c050100205403018250, 0x701403008150102f1, 0x1c0500c02054040182f0, 0x1c0500c0205404018300, 0x1c0500c0205404018320, 0x70140300815010311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_7 : ∀ m ∈ g17_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_7 all_nil (by decide +kernel)

def g17_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c0205404018310, 0x1c0400c0205405018370, 0x1c0400c0205405018380, 0x1c0400c02054050183a0, 0x1c0400c0205405018390, 0x140400c02054070183f0, 0x140400c0205407018400, 0x140400c0205407018410, 0x140400c0205407018420, 0x1c05018020540400c1b0, 0x1c05018020540400c1c0, 0x1c05018020540400c1d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_8 : ∀ m ∈ g17_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_8 all_nil (by decide +kernel)

def g17_9 : List (ℕ × List ℕ) := decodeGroup [0x1c05018020540400c1e0, 0x701006008150141f1, 0x1c04018020540500c1f0, 0x1c04018020540500c200, 0x1c04018020540500c210, 0x70100600815014221, 0x1c04018020540500c220, 0x5010060081501c271, 0x1404018020540700c270, 0x1404018020540700c280, 0x1404018020540700c290, 0x5010060081501c2a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_9 : ∀ m ∈ g17_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_9 all_nil (by decide +kernel)

def g17_10 : List (ℕ × List ℕ) := decodeGroup [0x1404018020540700c2a0, 0x1c0301802054050102b0, 0x1c0301802054050102c0, 0x1c0301802054050102d0, 0x1c0301802054050102e0, 0x14030180205407010330, 0x14030180205407010340, 0x14030180205407010350, 0x14030180205407010360, 0x400c06008150143b1, 0x100301802054070143b0, 0x100301802054070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_10 : ∀ m ∈ g17_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_10 all_nil (by decide +kernel)

def g17_11 : List (ℕ × List ℕ) := decodeGroup [0x400c06008150143d1, 0x100301802054070143d0, 0x100301802054070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17_11 : ∀ m ∈ g17_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g17_11 all_nil (by decide +kernel)

def g17 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008152]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d17 : ∀ m ∈ g17, Dead 8 m.1 m.2 :=
  dead_group (g17_1 ++ (g17_2 ++ (g17_3 ++ (g17_4 ++ (g17_5 ++ (g17_6 ++ (g17_7 ++ (g17_8 ++ (g17_9 ++ (g17_10 ++ g17_11)))))))))) 6 8 g17 (all_append d17_1 (all_append d17_2 (all_append d17_3 (all_append d17_4 (all_append d17_5 (all_append d17_6 (all_append d17_7 (all_append d17_8 (all_append d17_9 (all_append d17_10 d17_11)))))))))) (by decide +kernel)

def g18_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008431, 0x1c050100301802058430, 0x70140400c06058141, 0x70140400c06008141, 0x1c050100301802058140, 0x70140400c02018431, 0x1c050100300806058430, 0x70140400c02058131, 0x70140400c02018131, 0x1c050100300806058130, 0x7014040180200c7c1, 0x1c0501006008030587c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_1 : ∀ m ∈ g18_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_1 all_nil (by decide +kernel)

def g18_2 : List (ℕ × List ℕ) := decodeGroup [0x1c05010060090a2, 0x701404018020590a1, 0x7014040180200d0a1, 0x1c0501006008030590a0, 0x7014040180200c5f1, 0x1c0501006008030585f0, 0x1c05010060090b2, 0x701404018020590b1, 0x7014040180200d0b1, 0x1c0501006008030590b0, 0x70140301802010b41, 0x1c0500c0600804058b40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_2 : ∀ m ∈ g18_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_2 all_nil (by decide +kernel)

def g18_3 : List (ℕ × List ℕ) := decodeGroup [0x701403018020110c1, 0x1c0500c06008040590c0, 0x701403018020109b1, 0x1c0500c06008040589b0, 0x701403018020110d1, 0x1c0500c06008040590d0, 0x70100301802014e41, 0x1c0400c0600805058e40, 0x701003018020150e1, 0x1c0400c06008050590e0, 0x70100301802014cf1, 0x1c0400c0600805058cf0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_3 : ∀ m ∈ g18_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_3 all_nil (by decide +kernel)

def g18_4 : List (ℕ × List ℕ) := decodeGroup [0x701003018020150f1, 0x1c0400c06008050590f0, 0x5010030180201d101, 0x140400c0600807059100, 0x5010030180201d111, 0x140400c0600807059110, 0x5010030180201d121, 0x140400c0600807059120, 0x5010030180201d131, 0x140400c0600807059130, 0x70140400c16018141, 0x1c050100305806008140]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_4 : ∀ m ∈ g18_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_4 all_nil (by decide +kernel)

def g18_5 : List (ℕ × List ℕ) := decodeGroup [0x1c050100305806008160, 0x1c050100605803008080, 0x1c0501006058030080a0, 0x701403018160080c1, 0x1c0500c06058040080c0, 0x701403018160080e1, 0x1c0500c06058040080e0, 0x1c0400c0605805008100, 0x1c0400c0605805008120, 0x140400c0605807008180, 0x140400c06058070081a0, 0x1c0501002058242]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_5 : ∀ m ∈ g18_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_5 all_nil (by decide +kernel)

def g18_6 : List (ℕ × List ℕ) := decodeGroup [0x70140400816018241, 0x7014040081600c241, 0x1c050100205803018240, 0x7014040081600c261, 0x1c050100205803018260, 0x70140400816018251, 0x1c050100205803018250, 0x1c0500c0205804018300, 0x1c0500c0205804018310, 0x70100300816014371, 0x1c0400c0205805018370, 0x1c0400c0205805018380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_6 : ∀ m ∈ g18_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_6 all_nil (by decide +kernel)

def g18_7 : List (ℕ × List ℕ) := decodeGroup [0x70100300816014391, 0x1c0400c0205805018390, 0x5010030081601c3f1, 0x140400c02058070183f0, 0x140400c0205807018400, 0x5010030081601c421, 0x140400c0205807018420, 0x1c05018020580400c1b0, 0x1c05018020580400c1c0, 0x1c05018020580400c1e0, 0x701006008160141f1, 0x1c04018020580500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_7 : ∀ m ∈ g18_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_7 all_nil (by decide +kernel)

def g18_8 : List (ℕ × List ℕ) := decodeGroup [0x1c04018020580500c200, 0x70100600816014221, 0x1c04018020580500c220, 0x5010060081601c271, 0x1404018020580700c270, 0x1404018020580700c280, 0x5010060081601c2a1, 0x1404018020580700c2a0, 0x1c0301802058050102b0, 0x1c0301802058050102c0, 0x14030180205807010330, 0x14030180205807010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_8 : ∀ m ∈ g18_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_8 all_nil (by decide +kernel)

def g18_9 : List (ℕ × List ℕ) := decodeGroup [0x14030180205807010350, 0x400c06008160143b1, 0x100301802058070143b0, 0x100301802058070143c0, 0x400c06008160143d1, 0x100301802058070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18_9 : ∀ m ∈ g18_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g18_9 all_nil (by decide +kernel)

def g18 : List (ℕ × List ℕ) := decodeGroup [0x70140400c06008162]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d18 : ∀ m ∈ g18, Dead 8 m.1 m.2 :=
  dead_group (g18_1 ++ (g18_2 ++ (g18_3 ++ (g18_4 ++ (g18_5 ++ (g18_6 ++ (g18_7 ++ (g18_8 ++ g18_9)))))))) 6 8 g18 (all_append d18_1 (all_append d18_2 (all_append d18_3 (all_append d18_4 (all_append d18_5 (all_append d18_6 (all_append d18_7 (all_append d18_8 d18_9)))))))) (by decide +kernel)

def g19_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008431, 0x18050100301c0205c430, 0x60140400c0705c191, 0x60140400c07008191, 0x18050100301c0205c190, 0x60140400c0201c431, 0x1805010030080705c430, 0x60140400c0205c1a1, 0x60140400c0201c1a1, 0x1805010030080705c1a0, 0x60140401c0200c501, 0x1805010070080305c500]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_1 : ∀ m ∈ g19_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_1 all_nil (by decide +kernel)

def g19_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d141, 0x1805010070080305d140, 0x60140401c0200c701, 0x1805010070080305c700, 0x60140401c0200d151, 0x1805010070080305d150, 0x60140301c020108e1, 0x180500c070080405c8e0, 0x180500c07009162, 0x60140301c0205d161, 0x60140301c02011161, 0x180500c070080405d160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_2 : ∀ m ∈ g19_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_2 all_nil (by decide +kernel)

def g19_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c02010aa1, 0x180500c070080405caa0, 0x180500c07009172, 0x60140301c0205d171, 0x60140301c02011171, 0x180500c070080405d170, 0x60100301c02014c41, 0x180400c070080505cc40, 0x60100301c02015181, 0x180400c070080505d180, 0x60100301c02014dc1, 0x180400c070080505cdc0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_3 : ∀ m ∈ g19_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_3 all_nil (by decide +kernel)

def g19_4 : List (ℕ × List ℕ) := decodeGroup [0x60100301c02015191, 0x180400c070080505d190, 0x50100301c02018f21, 0x140400c070080605cf20, 0x50100301c020191a1, 0x140400c070080605d1a0, 0x50100301c02019061, 0x140400c070080605d060, 0x50100301c020191b1, 0x140400c070080605d1b0, 0x18050100305c07008170, 0x60140400c17008181]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_4 : ∀ m ∈ g19_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_4 all_nil (by decide +kernel)

def g19_5 : List (ℕ × List ℕ) := decodeGroup [0x60140400c1701c181, 0x18050100305c07008180, 0x60140400c170081a1, 0x18050100305c070081a0, 0x18050100705c03008080, 0x18050100705c030080a0, 0x60140301c170080c1, 0x180500c0705c040080c0, 0x60140301c170080e1, 0x180500c0705c040080e0, 0x180400c0705c050080f0, 0x180400c0705c05008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_5 : ∀ m ∈ g19_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_5 all_nil (by decide +kernel)

def g19_6 : List (ℕ × List ℕ) := decodeGroup [0x180400c0705c05008120, 0x140400c0705c06008140, 0x140400c0705c06008160, 0x6014040081701c271, 0x18050100205c0301c270, 0x18050100205c0301c280, 0x6014040081701c2a1, 0x18050100205c0301c2a0, 0x18050100205c0301c290, 0x60140300817010331, 0x180500c0205c0401c330, 0x180500c0205c0401c340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_6 : ∀ m ∈ g19_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_6 all_nil (by decide +kernel)

def g19_7 : List (ℕ × List ℕ) := decodeGroup [0x180500c0205c0401c360, 0x60140300817010351, 0x180500c0205c0401c350, 0x601003008170143b1, 0x180400c0205c0501c3b0, 0x180400c0205c0501c3c0, 0x180400c0205c0501c3e0, 0x601003008170143d1, 0x180400c0205c0501c3d0, 0x140400c0205c0601c3f0, 0x140400c0205c0601c400, 0x140400c0205c0601c420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_7 : ∀ m ∈ g19_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_7 all_nil (by decide +kernel)

def g19_8 : List (ℕ × List ℕ) := decodeGroup [0x180501c0205c0400c1b0, 0x180501c0205c0400c1c0, 0x180501c0205c0400c1e0, 0x601007008170141f1, 0x180401c0205c0500c1f0, 0x180401c0205c0500c200, 0x180401c0205c0500c210, 0x60100700817014221, 0x180401c0205c0500c220, 0x50100700817018241, 0x140401c0205c0600c240, 0x50100700817018251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_8 : ∀ m ∈ g19_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_8 all_nil (by decide +kernel)

def g19_9 : List (ℕ × List ℕ) := decodeGroup [0x140401c0205c0600c250, 0x140401c0205c0600c260, 0x180301c0205c050102b0, 0x180301c0205c050102c0, 0x180301c0205c050102d0, 0x140301c0205c060102f0, 0x140301c0205c06010300, 0x140301c0205c06010310, 0x140301c0205c06010320, 0x100301c0205c06014370, 0x100301c0205c06014380, 0x100301c0205c06014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19_9 : ∀ m ∈ g19_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g19_9 all_nil (by decide +kernel)

def g19 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008172]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d19 : ∀ m ∈ g19, Dead 8 m.1 m.2 :=
  dead_group (g19_1 ++ (g19_2 ++ (g19_3 ++ (g19_4 ++ (g19_5 ++ (g19_6 ++ (g19_7 ++ (g19_8 ++ g19_9)))))))) 6 8 g19 (all_append d19_1 (all_append d19_2 (all_append d19_3 (all_append d19_4 (all_append d19_5 (all_append d19_6 (all_append d19_7 (all_append d19_8 d19_9)))))))) (by decide +kernel)

def g20_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c070601a1, 0x60140400c070081a1, 0x18050100301c020601a0, 0x60140400c07008431, 0x18050100301c02060430, 0x60140400c02060191, 0x60140400c0201c191, 0x18050100300807060190, 0x60140400c0201c431, 0x18050100300807060430, 0x1805010070091c2, 0x60140401c020611c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_1 : ∀ m ∈ g20_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_1 all_nil (by decide +kernel)

def g20_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d1c1, 0x180501007008030611c0, 0x60140401c0200c611, 0x18050100700803060610, 0x1805010070091d2, 0x60140401c020611d1, 0x60140401c0200d1d1, 0x180501007008030611d0, 0x60140401c0200c821, 0x18050100700803060820, 0x60140301c020111e1, 0x180500c07008040611e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_2 : ∀ m ∈ g20_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_2 all_nil (by decide +kernel)

def g20_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c020109d1, 0x180500c07008040609d0, 0x60140301c020111f1, 0x180500c07008040611f0, 0x60140301c02010ba1, 0x180500c0700804060ba0, 0x60100301c02015201, 0x180400c0700805061200, 0x60100301c02014d11, 0x180400c0700805060d10, 0x60100301c02015211, 0x180400c0700805061210]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_3 : ∀ m ∈ g20_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_3 all_nil (by decide +kernel)

def g20_4 : List (ℕ × List ℕ) := decodeGroup [0x60100301c02014ea1, 0x180400c0700805060ea0, 0x50100301c02019221, 0x140400c0700806061220, 0x50100301c02018fd1, 0x140400c0700806060fd0, 0x50100301c02019231, 0x140400c0700806061230, 0x50100301c02019121, 0x140400c0700806061120, 0x18050100306007008180, 0x60140301c180080c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_4 : ∀ m ∈ g20_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_4 all_nil (by decide +kernel)

def g20_5 : List (ℕ × List ℕ) := decodeGroup [0x180500c07060040080c0, 0x60140301c180080e1, 0x180500c07060040080e0, 0x180400c0706005008100, 0x180400c0706005008120, 0x1805010020600301c280, 0x180500c020600401c340, 0x180400c020600501c3c0, 0x140400c020600601c400, 0x180501c020600400c1c0, 0x180401c020600500c200, 0x50100700818018241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_5 : ∀ m ∈ g20_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_5 all_nil (by decide +kernel)

def g20_6 : List (ℕ × List ℕ) := decodeGroup [0x140401c020600600c240, 0x180301c02060050102b0, 0x180301c02060050102c0, 0x140301c0206006010300, 0x140301c0206006010310, 0x100301c0206006014380, 0x100301c0206006014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20_6 : ∀ m ∈ g20_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g20_6 all_nil (by decide +kernel)

def g20 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008182]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d20 : ∀ m ∈ g20, Dead 8 m.1 m.2 :=
  dead_group (g20_1 ++ (g20_2 ++ (g20_3 ++ (g20_4 ++ (g20_5 ++ g20_6))))) 6 8 g20 (all_append d20_1 (all_append d20_2 (all_append d20_3 (all_append d20_4 (all_append d20_5 d20_6))))) (by decide +kernel)

def g21_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008431, 0x18050100301c02064430, 0x60140400c07064171, 0x60140400c07008171, 0x18050100301c02064170, 0x60140400c0201c431, 0x18050100300807064430, 0x60140400c02064181, 0x60140400c0201c181, 0x18050100300807064180, 0x60140401c0200c521, 0x18050100700803064520]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_1 : ∀ m ∈ g21_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_1 all_nil (by decide +kernel)

def g21_2 : List (ℕ × List ℕ) := decodeGroup [0x180501007009242, 0x60140401c02065241, 0x60140401c0200d241, 0x18050100700803065240, 0x60140401c0200c721, 0x18050100700803064720, 0x180501007009252, 0x60140401c02065251, 0x60140401c0200d251, 0x18050100700803065250, 0x60140301c02010901, 0x180500c0700804064900]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_2 : ∀ m ∈ g21_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_2 all_nil (by decide +kernel)

def g21_3 : List (ℕ × List ℕ) := decodeGroup [0x180500c07009262, 0x60140301c02065261, 0x60140301c02011261, 0x180500c0700804065260, 0x60140301c02010ac1, 0x180500c0700804064ac0, 0x180500c07009272, 0x60140301c02065271, 0x60140301c02011271, 0x180500c0700804065270, 0x60100301c02014c61, 0x180400c0700805064c60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_3 : ∀ m ∈ g21_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_3 all_nil (by decide +kernel)

def g21_4 : List (ℕ × List ℕ) := decodeGroup [0x180400c07009282, 0x60100301c02065281, 0x60100301c02015281, 0x180400c0700805065280, 0x60100301c02014de1, 0x180400c0700805064de0, 0x180400c07009292, 0x60100301c02065291, 0x60100301c02015291, 0x180400c0700805065290, 0x50100301c02018f41, 0x140400c0700806064f40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_4 : ∀ m ∈ g21_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_4 all_nil (by decide +kernel)

def g21_5 : List (ℕ × List ℕ) := decodeGroup [0x140400c070092a2, 0x50100301c020652a1, 0x50100301c020192a1, 0x140400c07008060652a0, 0x50100301c02019081, 0x140400c0700806065080, 0x140400c070092b2, 0x50100301c020652b1, 0x50100301c020192b1, 0x140400c07008060652b0, 0x60140400c1901c171, 0x18050100306407008170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_5 : ∀ m ∈ g21_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_5 all_nil (by decide +kernel)

def g21_6 : List (ℕ × List ℕ) := decodeGroup [0x60140400c19008181, 0x18050100306407008180, 0x18050100306407008190, 0x1805010030641a2, 0x60140400c190081a1, 0x60140400c1901c1a1, 0x180501003064070081a0, 0x18050100706403008010, 0x18050100706403008080, 0x18050100706403008090, 0x180501007064030080a0, 0x180500c07064040080b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_6 : ∀ m ∈ g21_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_6 all_nil (by decide +kernel)

def g21_7 : List (ℕ × List ℕ) := decodeGroup [0x60140301c190080c1, 0x180500c07064040080c0, 0x180500c07064040080d0, 0x60140301c190080e1, 0x180500c07064040080e0, 0x180400c07064050080f0, 0x180400c0706405008100, 0x180400c0706405008120, 0x140400c0706406008130, 0x140400c0706406008140, 0x140400c0706406008150, 0x140400c0706406008160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_7 : ∀ m ∈ g21_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_7 all_nil (by decide +kernel)

def g21_8 : List (ℕ × List ℕ) := decodeGroup [0x6014040081901c271, 0x1805010020640301c270, 0x1805010020640301c280, 0x6014040081901c2a1, 0x1805010020640301c2a0, 0x1805010020640301c290, 0x60140300819010331, 0x180500c020640401c330, 0x180500c020640401c340, 0x180500c020640401c360, 0x60140300819010351, 0x180500c020640401c350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_8 : ∀ m ∈ g21_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_8 all_nil (by decide +kernel)

def g21_9 : List (ℕ × List ℕ) := decodeGroup [0x601003008190143b1, 0x180400c020640501c3b0, 0x180400c020640501c3c0, 0x180400c020640501c3e0, 0x601003008190143d1, 0x180400c020640501c3d0, 0x140400c020640601c3f0, 0x140400c020640601c400, 0x140400c020640601c420, 0x140400c020640601c410, 0x180501c020640400c1b0, 0x180501c020640400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_9 : ∀ m ∈ g21_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_9 all_nil (by decide +kernel)

def g21_10 : List (ℕ × List ℕ) := decodeGroup [0x180501c020640400c1d0, 0x180501c020640400c1e0, 0x601007008190141f1, 0x180401c020640500c1f0, 0x180401c020640500c200, 0x180401c020640500c210, 0x60100700819014221, 0x180401c020640500c220, 0x140401c020640600c230, 0x50100700819018241, 0x140401c020640600c240, 0x50100700819018251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_10 : ∀ m ∈ g21_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_10 all_nil (by decide +kernel)

def g21_11 : List (ℕ × List ℕ) := decodeGroup [0x140401c020640600c250, 0x140401c020640600c260, 0x180301c02064050102b0, 0x180301c02064050102c0, 0x180301c02064050102d0, 0x180301c02064050102e0, 0x140301c02064060102f0, 0x140301c0206406010300, 0x140301c0206406010310, 0x140301c0206406010320, 0x100301c0206406014370, 0x100301c0206406014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_11 : ∀ m ∈ g21_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_11 all_nil (by decide +kernel)

def g21_12 : List (ℕ × List ℕ) := decodeGroup [0x100301c0206406014390, 0x100301c02064060143a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21_12 : ∀ m ∈ g21_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g21_12 all_nil (by decide +kernel)

def g21 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008192]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d21 : ∀ m ∈ g21, Dead 8 m.1 m.2 :=
  dead_group (g21_1 ++ (g21_2 ++ (g21_3 ++ (g21_4 ++ (g21_5 ++ (g21_6 ++ (g21_7 ++ (g21_8 ++ (g21_9 ++ (g21_10 ++ (g21_11 ++ g21_12))))))))))) 6 8 g21 (all_append d21_1 (all_append d21_2 (all_append d21_3 (all_append d21_4 (all_append d21_5 (all_append d21_6 (all_append d21_7 (all_append d21_8 (all_append d21_9 (all_append d21_10 (all_append d21_11 d21_12))))))))))) (by decide +kernel)

def g22_1 : List (ℕ × List ℕ) := decodeGroup [0x60140400c07008431, 0x18050100301c02068430, 0x60140400c07068181, 0x60140400c07008181, 0x18050100301c02068180, 0x60140400c0201c431, 0x18050100300807068430, 0x60140400c02068171, 0x60140400c0201c171, 0x18050100300807068170, 0x60140401c0200c801, 0x18050100700803068800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_1 : ∀ m ∈ g22_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_1 all_nil (by decide +kernel)

def g22_2 : List (ℕ × List ℕ) := decodeGroup [0x60140401c0200d2c1, 0x180501007008030692c0, 0x60140401c0200c631, 0x18050100700803068630, 0x60140401c0200d2d1, 0x180501007008030692d0, 0x60140301c02010b81, 0x180500c0700804068b80, 0x60140301c020112e1, 0x180500c07008040692e0, 0x60140301c020109f1, 0x180500c07008040689f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_2 : ∀ m ∈ g22_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_2 all_nil (by decide +kernel)

def g22_3 : List (ℕ × List ℕ) := decodeGroup [0x60140301c020112f1, 0x180500c07008040692f0, 0x60100301c02014e81, 0x180400c0700805068e80, 0x60100301c02015301, 0x180400c0700805069300, 0x60100301c02014d31, 0x180400c0700805068d30, 0x60100301c02015311, 0x180400c0700805069310, 0x50100301c02019101, 0x140400c0700806069100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_3 : ∀ m ∈ g22_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_3 all_nil (by decide +kernel)

def g22_4 : List (ℕ × List ℕ) := decodeGroup [0x50100301c02019321, 0x140400c0700806069320, 0x50100301c02018ff1, 0x140400c0700806068ff0, 0x50100301c02019331, 0x140400c0700806069330, 0x60140400c1a01c181, 0x18050100306807008180, 0x180501003068070081a0, 0x60140301c1a0080c1, 0x180500c07068040080c0, 0x60140301c1a0080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_4 : ∀ m ∈ g22_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_4 all_nil (by decide +kernel)

def g22_5 : List (ℕ × List ℕ) := decodeGroup [0x180500c07068040080e0, 0x180400c0706805008100, 0x180400c0706805008120, 0x1805010020680301c280, 0x180500c020680401c340, 0x180400c020680501c3c0, 0x140400c020680601c400, 0x180501c020680400c1c0, 0x180401c020680500c200, 0x5010070081a018241, 0x140401c020680600c240, 0x180301c02068050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_5 : ∀ m ∈ g22_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_5 all_nil (by decide +kernel)

def g22_6 : List (ℕ × List ℕ) := decodeGroup [0x180301c02068050102c0, 0x140301c0206806010300, 0x140301c0206806010310, 0x100301c0206806014380, 0x100301c0206806014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22_6 : ∀ m ∈ g22_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g22_6 all_nil (by decide +kernel)

def g22 : List (ℕ × List ℕ) := decodeGroup [0x60140400c070081a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d22 : ∀ m ∈ g22, Dead 8 m.1 m.2 :=
  dead_group (g22_1 ++ (g22_2 ++ (g22_3 ++ (g22_4 ++ (g22_5 ++ g22_6))))) 6 8 g22 (all_append d22_1 (all_append d22_2 (all_append d22_3 (all_append d22_4 (all_append d22_5 d22_6))))) (by decide +kernel)

def g23_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c431, 0x1c06014020100306c430, 0x7018050080406c1d1, 0x7018050080400c1d1, 0x1c06014020100306c1d0, 0x70180500803010431, 0x1c060140200c0406c430, 0x7018050080306c1e1, 0x701805008030101e1, 0x1c060140200c0406c1e0, 0x70180501003008441, 0x1c060140400c0206c440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_1 : ∀ m ∈ g23_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_1 all_nil (by decide +kernel)

def g23_2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003009341, 0x1c060140400c0206d340, 0x70180501003008741, 0x1c060140400c0206c740, 0x70180501003009351, 0x1c060140400c0206d350, 0x70180201003015361, 0x1c060080400c0506d360, 0x70180201003015371, 0x1c060080400c0506d370, 0x70180201003015381, 0x1c060080400c0506d380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_2 : ∀ m ∈ g23_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_2 all_nil (by decide +kernel)

def g23_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015391, 0x1c060080400c0506d390, 0x701402010030193a1, 0x1c050080400c0606d3a0, 0x701402010030193b1, 0x1c050080400c0606d3b0, 0x701402010030193c1, 0x1c050080400c0606d3c0, 0x701402010030193d1, 0x1c050080400c0606d3d0, 0x6014020100301d3e1, 0x18050080400c0706d3e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_3 : ∀ m ∈ g23_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_3 all_nil (by decide +kernel)

def g23_4 : List (ℕ × List ℕ) := decodeGroup [0x6014020100301d3f1, 0x18050080400c0706d3f0, 0x6014020100301d401, 0x18050080400c0706d400, 0x6014020100301d411, 0x18050080400c0706d410, 0x1c060140206c0400c1b0, 0x1c060140206c1c2, 0x7018050081b00c1c1, 0x7018050081b0101c1, 0x1c060140206c0400c1c0, 0x1c060140406c0200c080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_4 : ∀ m ∈ g23_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_4 all_nil (by decide +kernel)

def g23_5 : List (ℕ × List ℕ) := decodeGroup [0x1c060140406c0200c0a0, 0x1c060080406c0500c200, 0x7014020101b018241, 0x1c050080406c0600c240, 0x7014020101b018251, 0x1c050080406c0600c250, 0x18050080406c0700c280, 0x70180500c1b0080c1, 0x1c060140306c020100c0, 0x70180500c1b0080e1, 0x1c060140306c020100e0, 0x1c060080306c050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_5 : ∀ m ∈ g23_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_5 all_nil (by decide +kernel)

def g23_6 : List (ℕ × List ℕ) := decodeGroup [0x1c060080306c050102c0, 0x1c050080306c06010300, 0x1c050080306c06010310, 0x18050080306c07010330, 0x18050080306c07010340, 0x1c060100306c05008100, 0x1c060100306c05008120, 0x18050100306c07008180, 0x18050100306c070081a0, 0x1c020100306c06014380, 0x1c020100306c06014390, 0x60080400c1b0143b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_6 : ∀ m ∈ g23_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_6 all_nil (by decide +kernel)

def g23_7 : List (ℕ × List ℕ) := decodeGroup [0x18020100306c070143b0, 0x18020100306c070143c0, 0x14020100306c07018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23_7 : ∀ m ∈ g23_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g23_7 all_nil (by decide +kernel)

def g23 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d23 : ∀ m ∈ g23, Dead 8 m.1 m.2 :=
  dead_group (g23_1 ++ (g23_2 ++ (g23_3 ++ (g23_4 ++ (g23_5 ++ (g23_6 ++ g23_7)))))) 6 8 g23 (all_append d23_1 (all_append d23_2 (all_append d23_3 (all_append d23_4 (all_append d23_5 (all_append d23_6 d23_7)))))) (by decide +kernel)

def g24_1 : List (ℕ × List ℕ) := decodeGroup [0x701805008040701e1, 0x7018050080400c1e1, 0x1c0601402010030701e0, 0x7018050080400c431, 0x1c060140201003070430, 0x701805008030701d1, 0x701805008030101d1, 0x1c060140200c040701d0, 0x70180500803010431, 0x1c060140200c04070430, 0x70180501003009421, 0x1c060140400c02071420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_1 : ∀ m ∈ g24_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_1 all_nil (by decide +kernel)

def g24_2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003008551, 0x1c060140400c02070550, 0x70180501003009431, 0x1c060140400c02071430, 0x70180501003008661, 0x1c060140400c02070660, 0x70180201003015441, 0x1c060080400c05071440, 0x70180201003015451, 0x1c060080400c05071450, 0x70180201003015461, 0x1c060080400c05071460]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_2 : ∀ m ∈ g24_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_2 all_nil (by decide +kernel)

def g24_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015471, 0x1c060080400c05071470, 0x70140201003019481, 0x1c050080400c06071480, 0x70140201003019491, 0x1c050080400c06071490, 0x701402010030194a1, 0x1c050080400c060714a0, 0x701402010030194b1, 0x1c050080400c060714b0, 0x6014020100301d4c1, 0x18050080400c070714c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_3 : ∀ m ∈ g24_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_3 all_nil (by decide +kernel)

def g24_4 : List (ℕ × List ℕ) := decodeGroup [0x6014020100301d4d1, 0x18050080400c070714d0, 0x6014020100301d4e1, 0x18050080400c070714e0, 0x6014020100301d4f1, 0x18050080400c070714f0, 0x1c06014020700400c1c0, 0x1c06008040700500c200, 0x70180500c1c0080c1, 0x1c0601403070020100c0, 0x1c0600803070050102c0, 0x1c050080307006010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_4 : ∀ m ∈ g24_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_4 all_nil (by decide +kernel)

def g24_5 : List (ℕ × List ℕ) := decodeGroup [0x18050080307007010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24_5 : ∀ m ∈ g24_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g24_5 all_nil (by decide +kernel)

def g24 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d24 : ∀ m ∈ g24, Dead 8 m.1 m.2 :=
  dead_group (g24_1 ++ (g24_2 ++ (g24_3 ++ (g24_4 ++ g24_5)))) 6 8 g24 (all_append d24_1 (all_append d24_2 (all_append d24_3 (all_append d24_4 d24_5)))) (by decide +kernel)

def g25_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c431, 0x1c060140201003074430, 0x701805008040741b1, 0x7018050080400c1b1, 0x1c0601402010030741b0, 0x70180500803010431, 0x1c060140200c04074430, 0x701805008030741c1, 0x701805008030101c1, 0x1c060140200c040741c0, 0x70180501003008461, 0x1c060140400c02074460]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_1 : ∀ m ∈ g25_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_1 all_nil (by decide +kernel)

def g25_2 : List (ℕ × List ℕ) := decodeGroup [0x70180501003009501, 0x1c060140400c02075500, 0x70180501003008761, 0x1c060140400c02074760, 0x70180501003009511, 0x1c060140400c02075510, 0x70180201003015521, 0x1c060080400c05075520, 0x70180201003015531, 0x1c060080400c05075530, 0x70180201003015541, 0x1c060080400c05075540]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_2 : ∀ m ∈ g25_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_2 all_nil (by decide +kernel)

def g25_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015551, 0x1c060080400c05075550, 0x70140201003019561, 0x1c050080400c06075560, 0x1c050080400d572, 0x70140201003075571, 0x70140201003019571, 0x1c050080400c06075570, 0x70140201003019581, 0x1c050080400c06075580, 0x1c050080400d592, 0x70140201003075591]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_3 : ∀ m ∈ g25_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_3 all_nil (by decide +kernel)

def g25_4 : List (ℕ × List ℕ) := decodeGroup [0x70140201003019591, 0x1c050080400c06075590, 0x6014020100301d5a1, 0x18050080400c070755a0, 0x6014020100301d5b1, 0x18050080400c070755b0, 0x6014020100301d5c1, 0x18050080400c070755c0, 0x6014020100301d5d1, 0x18050080400c070755d0, 0x7018050081d0101b1, 0x1c06014020740400c1b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_4 : ∀ m ∈ g25_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_4 all_nil (by decide +kernel)

def g25_5 : List (ℕ × List ℕ) := decodeGroup [0x7018050081d00c1c1, 0x1c06014020740400c1c0, 0x1c06014020740400c1d0, 0x1c06014020741e2, 0x7018050081d00c1e1, 0x7018050081d0101e1, 0x1c06014020740400c1e0, 0x1c06014040740200c080, 0x1c06014040740200c0a0, 0x1c06014040740200c090, 0x7018020101d0141f1, 0x1c06008040740500c1f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_5 : ∀ m ∈ g25_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_5 all_nil (by decide +kernel)

def g25_6 : List (ℕ × List ℕ) := decodeGroup [0x1c06008040740500c200, 0x1c06008040740500c210, 0x7018020101d014221, 0x1c06008040740500c220, 0x7014020101d018241, 0x1c05008040740600c240, 0x7014020101d018251, 0x1c05008040740600c250, 0x1c05008040740600c260, 0x6014020101d01c271, 0x1805008040740700c270, 0x1805008040740700c280]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_6 : ∀ m ∈ g25_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_6 all_nil (by decide +kernel)

def g25_7 : List (ℕ × List ℕ) := decodeGroup [0x1805008040740700c290, 0x6014020101d01c2a1, 0x1805008040740700c2a0, 0x1c0601403074020100b0, 0x70180500c1d0080c1, 0x1c0601403074020100c0, 0x70180500c1d0080e1, 0x1c0601403074020100e0, 0x1c0601403074020100d0, 0x1c0600803074050102b0, 0x1c0600803074050102c0, 0x1c0600803074050102d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_7 : ∀ m ∈ g25_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_7 all_nil (by decide +kernel)

def g25_8 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803074050102e0, 0x1c0500803074060102f0, 0x1c050080307406010300, 0x1c050080307406010310, 0x1c050080307406010320, 0x18050080307407010330, 0x18050080307407010340, 0x18050080307407010350, 0x18050080307407010360, 0x1c0601003074050080f0, 0x1c060100307405008100, 0x1c060100307405008120]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_8 : ∀ m ∈ g25_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_8 all_nil (by decide +kernel)

def g25_9 : List (ℕ × List ℕ) := decodeGroup [0x1c050100307406008130, 0x1c050100307406008140, 0x1c050100307406008160, 0x18050100307407008170, 0x18050100307407008180, 0x180501003074070081a0, 0x1c020100307406014370, 0x1c020100307406014380, 0x1c020100307406014390, 0x1c0201003074060143a0, 0x60080400c1d0143b1, 0x180201003074070143b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_9 : ∀ m ∈ g25_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_9 all_nil (by decide +kernel)

def g25_10 : List (ℕ × List ℕ) := decodeGroup [0x180201003074070143c0, 0x60080400c1d0143d1, 0x180201003074070143d0, 0x180201003074070143e0, 0x140201003074070183f0, 0x14020100307407018400, 0x14020100307407018410, 0x14020100307407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25_10 : ∀ m ∈ g25_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g25_10 all_nil (by decide +kernel)

def g25 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d25 : ∀ m ∈ g25, Dead 8 m.1 m.2 :=
  dead_group (g25_1 ++ (g25_2 ++ (g25_3 ++ (g25_4 ++ (g25_5 ++ (g25_6 ++ (g25_7 ++ (g25_8 ++ (g25_9 ++ g25_10))))))))) 6 8 g25 (all_append d25_1 (all_append d25_2 (all_append d25_3 (all_append d25_4 (all_append d25_5 (all_append d25_6 (all_append d25_7 (all_append d25_8 (all_append d25_9 d25_10))))))))) (by decide +kernel)

def g26_1 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c431, 0x1c060140201003078430, 0x701805008040781c1, 0x7018050080400c1c1, 0x1c0601402010030781c0, 0x70180500803010431, 0x1c060140200c04078430, 0x701805008030781b1, 0x701805008030101b1, 0x1c060140200c040781b0, 0x70180501003008641, 0x1c060140400c02078640]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_1 : ∀ m ∈ g26_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_1 all_nil (by decide +kernel)

def g26_2 : List (ℕ × List ℕ) := decodeGroup [0x701805010030095e1, 0x1c060140400c020795e0, 0x70180501003008571, 0x1c060140400c02078570, 0x701805010030095f1, 0x1c060140400c020795f0, 0x70180201003015601, 0x1c060080400c05079600, 0x70180201003015611, 0x1c060080400c05079610, 0x70180201003015621, 0x1c060080400c05079620]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_2 : ∀ m ∈ g26_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_2 all_nil (by decide +kernel)

def g26_3 : List (ℕ × List ℕ) := decodeGroup [0x70180201003015631, 0x1c060080400c05079630, 0x70140201003019641, 0x1c050080400c06079640, 0x70140201003019651, 0x1c050080400c06079650, 0x70140201003019661, 0x1c050080400c06079660, 0x70140201003019671, 0x1c050080400c06079670, 0x6014020100301d681, 0x18050080400c07079680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_3 : ∀ m ∈ g26_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_3 all_nil (by decide +kernel)

def g26_4 : List (ℕ × List ℕ) := decodeGroup [0x6014020100301d691, 0x18050080400c07079690, 0x6014020100301d6a1, 0x18050080400c070796a0, 0x6014020100301d6b1, 0x18050080400c070796b0, 0x7018050081e00c1b1, 0x1c06014020780400c1b0, 0x7018050081e0101c1, 0x1c06014020780400c1c0, 0x1c06014020780400c1e0, 0x1c06014040780200c080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_4 : ∀ m ∈ g26_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_4 all_nil (by decide +kernel)

def g26_5 : List (ℕ × List ℕ) := decodeGroup [0x1c06014040780200c0a0, 0x7018020101e0141f1, 0x1c06008040780500c1f0, 0x1c06008040780500c200, 0x7018020101e014221, 0x1c06008040780500c220, 0x7014020101e018241, 0x1c05008040780600c240, 0x7014020101e018251, 0x1c05008040780600c250, 0x6014020101e01c271, 0x1805008040780700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_5 : ∀ m ∈ g26_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_5 all_nil (by decide +kernel)

def g26_6 : List (ℕ × List ℕ) := decodeGroup [0x1805008040780700c280, 0x70180500c1e0080c1, 0x1c0601403078020100c0, 0x70180500c1e0080e1, 0x1c0601403078020100e0, 0x1c0600803078050102b0, 0x1c0600803078050102c0, 0x1c050080307806010300, 0x1c050080307806010310, 0x18050080307807010330, 0x18050080307807010340, 0x1c060100307805008100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_6 : ∀ m ∈ g26_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_6 all_nil (by decide +kernel)

def g26_7 : List (ℕ × List ℕ) := decodeGroup [0x1c060100307805008120, 0x18050100307807008180, 0x180501003078070081a0, 0x1c020100307806014380, 0x1c020100307806014390, 0x60080400c1e0143b1, 0x180201003078070143b0, 0x180201003078070143c0, 0x14020100307807018400, 0x14020100307807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26_7 : ∀ m ∈ g26_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g26_7 all_nil (by decide +kernel)

def g26 : List (ℕ × List ℕ) := decodeGroup [0x7018050080400c1e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d26 : ∀ m ∈ g26, Dead 8 m.1 m.2 :=
  dead_group (g26_1 ++ (g26_2 ++ (g26_3 ++ (g26_4 ++ (g26_5 ++ (g26_6 ++ g26_7)))))) 6 8 g26 (all_append d26_1 (all_append d26_2 (all_append d26_3 (all_append d26_4 (all_append d26_5 (all_append d26_6 d26_7)))))) (by decide +kernel)

def g27_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080507c431, 0x1c060100207c222, 0x1c0601002014222, 0x7018040080507c221, 0x7018040140207c481, 0x7018040140207d6c1, 0x7018040140207c781, 0x7018040140207d6d1, 0x7018020140407d361, 0x7018020140407d6e1, 0x7018020140407d521, 0x7018020140407d6f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_1 : ∀ m ∈ g27_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_1 all_nil (by decide +kernel)

def g27_2 : List (ℕ × List ℕ) := decodeGroup [0x7010020140607d701, 0x1c0400805019712, 0x7010020140607d711, 0x1c0400805019722, 0x7010020140607d721, 0x7010020140607d731, 0x18040080501d742, 0x6010020140707d741, 0x6010020140707d751, 0x6010020140707d761, 0x18040080501d772, 0x6010020140707d771]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_2 : ∀ m ∈ g27_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_2 all_nil (by decide +kernel)

def g27_3 : List (ℕ × List ℕ) := decodeGroup [0x70180407c02014101, 0x70180407c02014121, 0x70180207c040142b1, 0x70180207c040142c1, 0x70100207c06014381, 0x70100207c06014391, 0x18040081f0143b2, 0x60100207c070143b1, 0x60100207c070143c1, 0x1c060141f0080c2, 0x70180507c040080c1, 0x1c060141f0080e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_3 : ∀ m ∈ g27_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_3 all_nil (by decide +kernel)

def g27_4 : List (ℕ × List ℕ) := decodeGroup [0x70180507c040080e1, 0x60100507c07008181, 0x60100507c070081a1, 0x70080507c06010301, 0x70080507c06010311, 0x60080507c07010331, 0x60080507c07010341, 0x40080507c07018401, 0x40080507c07018421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27_4 : ∀ m ∈ g27_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g27_4 all_nil (by decide +kernel)

def g27 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020141f3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d27 : ∀ m ∈ g27, Dead 8 m.1 m.2 :=
  dead_group (g27_1 ++ (g27_2 ++ (g27_3 ++ g27_4))) 6 8 g27 (all_append d27_1 (all_append d27_2 (all_append d27_3 d27_4))) (by decide +kernel)

def g28_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080507c431, 0x7018040080500c431, 0x1c06010020140307c430, 0x7018040080507c211, 0x7018040080500c211, 0x1c06010020140307c210, 0x70180400803014431, 0x1c060100200c0507c430, 0x7018040080307c221, 0x70180400803014221, 0x1c060100200c0507c220, 0x70180401403008481]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_1 : ∀ m ∈ g28_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_1 all_nil (by decide +kernel)

def g28_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100500c0207c480, 0x701804014030096c1, 0x1c060100500c0207d6c0, 0x70180401403008781, 0x1c060100500c0207c780, 0x701804014030096d1, 0x1c060100500c0207d6d0, 0x70180201403011361, 0x1c060080500c0407d360, 0x701802014030116e1, 0x1c060080500c0407d6e0, 0x70180201403011521]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_2 : ∀ m ∈ g28_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_2 all_nil (by decide +kernel)

def g28_3 : List (ℕ × List ℕ) := decodeGroup [0x1c060080500c0407d520, 0x701802014030116f1, 0x1c060080500c0407d6f0, 0x70100201403019701, 0x1c040080500c0607d700, 0x70100201403019711, 0x1c040080500c0607d710, 0x70100201403019721, 0x1c040080500c0607d720, 0x70100201403019731, 0x1c040080500c0607d730, 0x6010020140301d741]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_3 : ∀ m ∈ g28_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_3 all_nil (by decide +kernel)

def g28_4 : List (ℕ × List ℕ) := decodeGroup [0x18040080500c0707d740, 0x6010020140301d751, 0x18040080500c0707d750, 0x6010020140301d761, 0x18040080500c0707d760, 0x6010020140301d771, 0x18040080500c0707d770, 0x7018040081f0141f1, 0x1c060100207c0500c1f0, 0x1c060100207c202, 0x7018040081f00c201, 0x7018040081f014201]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_4 : ∀ m ∈ g28_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_4 all_nil (by decide +kernel)

def g28_5 : List (ℕ × List ℕ) := decodeGroup [0x1c060100207c0500c200, 0x7018040141f008081, 0x1c060100507c0200c080, 0x7018040141f0080a1, 0x1c060100507c0200c0a0, 0x7018020141f0101b1, 0x1c060080507c0400c1b0, 0x7018020141f0101c1, 0x1c060080507c0400c1c0, 0x7010020141f018241, 0x1c040080507c0600c240, 0x7010020141f018251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_5 : ∀ m ∈ g28_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_5 all_nil (by decide +kernel)

def g28_6 : List (ℕ × List ℕ) := decodeGroup [0x1c040080507c0600c250, 0x6010020141f01c271, 0x18040080507c0700c270, 0x6010020141f01c281, 0x18040080507c0700c280, 0x1c060100307c02014100, 0x1c060100307c02014120, 0x1c060080307c040142b0, 0x1c060080307c040142c0, 0x1c040080307c06014380, 0x1c040080307c06014390, 0x60100200c1f0143b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_6 : ∀ m ∈ g28_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_6 all_nil (by decide +kernel)

def g28_7 : List (ℕ × List ℕ) := decodeGroup [0x18040080307c070143b0, 0x18040080307c070143c0, 0x70180500c1f0080c1, 0x1c060140307c040080c0, 0x70180500c1f0080e1, 0x1c060140307c040080e0, 0x18040140307c07008180, 0x18040140307c070081a0, 0x1c020140307c06010300, 0x1c020140307c06010310, 0x18020140307c07010330, 0x18020140307c07010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_7 : ∀ m ∈ g28_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_7 all_nil (by decide +kernel)

def g28_8 : List (ℕ × List ℕ) := decodeGroup [0x10020140307c07018400, 0x10020140307c07018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28_8 : ∀ m ∈ g28_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g28_8 all_nil (by decide +kernel)

def g28 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c1f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d28 : ∀ m ∈ g28, Dead 8 m.1 m.2 :=
  dead_group (g28_1 ++ (g28_2 ++ (g28_3 ++ (g28_4 ++ (g28_5 ++ (g28_6 ++ (g28_7 ++ g28_8))))))) 6 8 g28 (all_append d28_1 (all_append d28_2 (all_append d28_3 (all_append d28_4 (all_append d28_5 (all_append d28_6 (all_append d28_7 d28_8))))))) (by decide +kernel)

def g29_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0601002014222, 0x70180400805080221, 0x7018040080500c221, 0x1c060100201403080220, 0x7018040080500c431, 0x1c060100201403080430, 0x70180400803080211, 0x70180400803014211, 0x1c060100200c05080210, 0x70180400803014431, 0x1c060100200c05080430, 0x70180401403009781]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_1 : ∀ m ∈ g29_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_1 all_nil (by decide +kernel)

def g29_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100500c02081780, 0x70180401403008591, 0x1c060100500c02080590, 0x70180401403009791, 0x1c060100500c02081790, 0x701804014030086a1, 0x1c060100500c020806a0, 0x701802014030117a1, 0x1c060080500c040817a0, 0x70180201403011451, 0x1c060080500c04081450, 0x701802014030117b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_2 : ∀ m ∈ g29_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_2 all_nil (by decide +kernel)

def g29_3 : List (ℕ × List ℕ) := decodeGroup [0x1c060080500c040817b0, 0x70180201403011621, 0x1c060080500c04081620, 0x701002014030197c1, 0x1c040080500c060817c0, 0x701002014030197d1, 0x1c040080500c060817d0, 0x701002014030197e1, 0x1c040080500c060817e0, 0x701002014030197f1, 0x1c040080500c060817f0, 0x18040080500d802]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_3 : ∀ m ∈ g29_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_3 all_nil (by decide +kernel)

def g29_4 : List (ℕ × List ℕ) := decodeGroup [0x60100201403081801, 0x6010020140301d801, 0x18040080500c07081800, 0x6010020140301d811, 0x18040080500c07081810, 0x18040080500d822, 0x60100201403081821, 0x6010020140301d821, 0x18040080500c07081820, 0x6010020140301d831, 0x18040080500c07081830, 0x1c06010020800500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_4 : ∀ m ∈ g29_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_4 all_nil (by decide +kernel)

def g29_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0600803080040142c0, 0x70180500c200080c1, 0x1c0601403080040080c0, 0x1c020140308006010300, 0x18020140308007010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29_5 : ∀ m ∈ g29_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g29_5 all_nil (by decide +kernel)

def g29 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c202]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d29 : ∀ m ∈ g29, Dead 8 m.1 m.2 :=
  dead_group (g29_1 ++ (g29_2 ++ (g29_3 ++ (g29_4 ++ g29_5)))) 6 8 g29 (all_append d29_1 (all_append d29_2 (all_append d29_3 (all_append d29_4 d29_5)))) (by decide +kernel)

def g30_1 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c431, 0x1c060100201403084430, 0x1c06010020141f2, 0x701804008050841f1, 0x7018040080500c1f1, 0x1c0601002014030841f0, 0x70180400803014431, 0x1c060100200c05084430, 0x70180400803084201, 0x70180400803014201, 0x1c060100200c05084200, 0x701804014030084a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_1 : ∀ m ∈ g30_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_1 all_nil (by decide +kernel)

def g30_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100500c020844a0, 0x70180401403009841, 0x1c060100500c02085840, 0x701804014030087a1, 0x1c060100500c020847a0, 0x70180401403009851, 0x1c060100500c02085850, 0x70180201403011381, 0x1c060080500c04085380, 0x70180201403011861, 0x1c060080500c04085860, 0x70180201403011541]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_2 : ∀ m ∈ g30_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_2 all_nil (by decide +kernel)

def g30_3 : List (ℕ × List ℕ) := decodeGroup [0x1c060080500c04085540, 0x70180201403011871, 0x1c060080500c04085870, 0x70100201403019881, 0x1c040080500c06085880, 0x70100201403019891, 0x1c040080500c06085890, 0x701002014030198a1, 0x1c040080500c060858a0, 0x701002014030198b1, 0x1c040080500c060858b0, 0x6010020140301d8c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_3 : ∀ m ∈ g30_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_3 all_nil (by decide +kernel)

def g30_4 : List (ℕ × List ℕ) := decodeGroup [0x18040080500c070858c0, 0x18040080500d8d2, 0x601002014030858d1, 0x6010020140301d8d1, 0x18040080500c070858d0, 0x6010020140301d8e1, 0x18040080500c070858e0, 0x18040080500d8f2, 0x601002014030858f1, 0x6010020140301d8f1, 0x18040080500c070858f0, 0x701804008210141f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_4 : ∀ m ∈ g30_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_4 all_nil (by decide +kernel)

def g30_5 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020840500c1f0, 0x7018040082100c201, 0x1c06010020840500c200, 0x1c06010020840500c210, 0x1c0601002084222, 0x7018040082100c221, 0x70180400821014221, 0x1c06010020840500c220, 0x1c06010050840200c080, 0x1c06010050840200c0a0, 0x1c06008050840400c1b0, 0x1c06008050840400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_5 : ∀ m ∈ g30_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_5 all_nil (by decide +kernel)

def g30_6 : List (ℕ × List ℕ) := decodeGroup [0x1c06008050840400c1e0, 0x70100201421018241, 0x1c04008050840600c240, 0x70100201421018251, 0x1c04008050840600c250, 0x1c04008050840600c260, 0x6010020142101c271, 0x1804008050840700c270, 0x1804008050840700c280, 0x6010020142101c2a1, 0x1804008050840700c2a0, 0x1c060100308402014100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_6 : ∀ m ∈ g30_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_6 all_nil (by decide +kernel)

def g30_7 : List (ℕ × List ℕ) := decodeGroup [0x1c060100308402014120, 0x1c0600803084040142b0, 0x1c0600803084040142c0, 0x1c0600803084040142d0, 0x1c040080308406014370, 0x1c040080308406014380, 0x1c040080308406014390, 0x60100200c210143b1, 0x180400803084070143b0, 0x180400803084070143c0, 0x60100200c210143d1, 0x180400803084070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_7 : ∀ m ∈ g30_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_7 all_nil (by decide +kernel)

def g30_8 : List (ℕ × List ℕ) := decodeGroup [0x70180500c210080c1, 0x1c0601403084040080c0, 0x70180500c210080e1, 0x1c0601403084040080e0, 0x1c040140308406008140, 0x1c040140308406008160, 0x18040140308407008180, 0x180401403084070081a0, 0x1c0201403084060102f0, 0x1c020140308406010300, 0x1c020140308406010310, 0x18020140308407010330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_8 : ∀ m ∈ g30_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_8 all_nil (by decide +kernel)

def g30_9 : List (ℕ × List ℕ) := decodeGroup [0x18020140308407010340, 0x18020140308407010350, 0x100201403084070183f0, 0x10020140308407018400, 0x10020140308407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30_9 : ∀ m ∈ g30_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g30_9 all_nil (by decide +kernel)

def g30 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c212]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d30 : ∀ m ∈ g30, Dead 8 m.1 m.2 :=
  dead_group (g30_1 ++ (g30_2 ++ (g30_3 ++ (g30_4 ++ (g30_5 ++ (g30_6 ++ (g30_7 ++ (g30_8 ++ g30_9)))))))) 6 8 g30 (all_append d30_1 (all_append d30_2 (all_append d30_3 (all_append d30_4 (all_append d30_5 (all_append d30_6 (all_append d30_7 (all_append d30_8 d30_9)))))))) (by decide +kernel)

def g31_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400805088431, 0x1c06010020881f2, 0x1c06010020141f2, 0x701804008050881f1, 0x70180401402088681, 0x70180401402089901, 0x701804014020885b1, 0x70180401402089911, 0x70180201404089601, 0x70180201404089921, 0x70180201404089471, 0x70180201404089931]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_1 : ∀ m ∈ g31_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_1 all_nil (by decide +kernel)

def g31_2 : List (ℕ × List ℕ) := decodeGroup [0x70100201406089941, 0x1c0400805019952, 0x70100201406089951, 0x1c0400805019962, 0x70100201406089961, 0x70100201406089971, 0x18040080501d982, 0x60100201407089981, 0x60100201407089991, 0x601002014070899a1, 0x18040080501d9b2, 0x601002014070899b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_2 : ∀ m ∈ g31_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_2 all_nil (by decide +kernel)

def g31_3 : List (ℕ × List ℕ) := decodeGroup [0x70180408802014101, 0x70180408802014121, 0x701802088040142b1, 0x701802088040142c1, 0x70100208806014381, 0x70100208806014391, 0x1804008220143b2, 0x601002088070143b1, 0x601002088070143c1, 0x1c06014220080c2, 0x701805088040080c1, 0x1c06014220080e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_3 : ∀ m ∈ g31_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_3 all_nil (by decide +kernel)

def g31_4 : List (ℕ × List ℕ) := decodeGroup [0x701805088040080e1, 0x60100508807008181, 0x601005088070081a1, 0x70080508806010301, 0x70080508806010311, 0x60080508807010331, 0x60080508807010341, 0x40080508807018401, 0x40080508807018421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31_4 : ∀ m ∈ g31_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g31_4 all_nil (by decide +kernel)

def g31 : List (ℕ × List ℕ) := decodeGroup [0x1c0601002014223]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d31 : ∀ m ∈ g31, Dead 8 m.1 m.2 :=
  dead_group (g31_1 ++ (g31_2 ++ (g31_3 ++ g31_4))) 6 8 g31 (all_append d31_1 (all_append d31_2 (all_append d31_3 d31_4))) (by decide +kernel)

def g32_1 : List (ℕ × List ℕ) := decodeGroup [0x70180400805088431, 0x7018040080500c431, 0x1c060100201403088430, 0x70180400805088201, 0x7018040080500c201, 0x1c060100201403088200, 0x70180400803014431, 0x1c060100200c05088430, 0x701804008030881f1, 0x701804008030141f1, 0x1c060100200c050881f0, 0x70180401403008681]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_1 : ∀ m ∈ g32_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_1 all_nil (by decide +kernel)

def g32_2 : List (ℕ × List ℕ) := decodeGroup [0x1c060100500c02088680, 0x70180401403009901, 0x1c060100500c02089900, 0x701804014030085b1, 0x1c060100500c020885b0, 0x70180401403009911, 0x1c060100500c02089910, 0x70180201403011601, 0x1c060080500c04089600, 0x70180201403011921, 0x1c060080500c04089920, 0x70180201403011471]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_2 : ∀ m ∈ g32_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_2 all_nil (by decide +kernel)

def g32_3 : List (ℕ × List ℕ) := decodeGroup [0x1c060080500c04089470, 0x70180201403011931, 0x1c060080500c04089930, 0x70100201403019941, 0x1c040080500c06089940, 0x70100201403019951, 0x1c040080500c06089950, 0x70100201403019961, 0x1c040080500c06089960, 0x70100201403019971, 0x1c040080500c06089970, 0x6010020140301d981]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_3 : ∀ m ∈ g32_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_3 all_nil (by decide +kernel)

def g32_4 : List (ℕ × List ℕ) := decodeGroup [0x18040080500c07089980, 0x6010020140301d991, 0x18040080500c07089990, 0x6010020140301d9a1, 0x18040080500c070899a0, 0x6010020140301d9b1, 0x18040080500c070899b0, 0x1c06010020881f2, 0x7018040082200c1f1, 0x701804008220141f1, 0x1c06010020880500c1f0, 0x70180400822014201]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_4 : ∀ m ∈ g32_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_4 all_nil (by decide +kernel)

def g32_5 : List (ℕ × List ℕ) := decodeGroup [0x1c06010020880500c200, 0x70180400822014221, 0x1c06010020880500c220, 0x70180401422008081, 0x1c06010050880200c080, 0x701804014220080a1, 0x1c06010050880200c0a0, 0x701802014220101b1, 0x1c06008050880400c1b0, 0x701802014220101c1, 0x1c06008050880400c1c0, 0x70100201422018241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_5 : ∀ m ∈ g32_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_5 all_nil (by decide +kernel)

def g32_6 : List (ℕ × List ℕ) := decodeGroup [0x1c04008050880600c240, 0x70100201422018251, 0x1c04008050880600c250, 0x6010020142201c271, 0x1804008050880700c270, 0x6010020142201c281, 0x1804008050880700c280, 0x1c060100308802014100, 0x1c060100308802014120, 0x1c0600803088040142b0, 0x1c0600803088040142c0, 0x1c040080308806014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_6 : ∀ m ∈ g32_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_6 all_nil (by decide +kernel)

def g32_7 : List (ℕ × List ℕ) := decodeGroup [0x1c040080308806014390, 0x60100200c220143b1, 0x180400803088070143b0, 0x180400803088070143c0, 0x70180500c220080c1, 0x1c0601403088040080c0, 0x70180500c220080e1, 0x1c0601403088040080e0, 0x18040140308807008180, 0x180401403088070081a0, 0x1c020140308806010300, 0x1c020140308806010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_7 : ∀ m ∈ g32_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_7 all_nil (by decide +kernel)

def g32_8 : List (ℕ × List ℕ) := decodeGroup [0x18020140308807010330, 0x18020140308807010340, 0x10020140308807018400, 0x10020140308807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32_8 : ∀ m ∈ g32_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g32_8 all_nil (by decide +kernel)

def g32 : List (ℕ × List ℕ) := decodeGroup [0x7018040080500c222]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d32 : ∀ m ∈ g32, Dead 8 m.1 m.2 :=
  dead_group (g32_1 ++ (g32_2 ++ (g32_3 ++ (g32_4 ++ (g32_5 ++ (g32_6 ++ (g32_7 ++ g32_8))))))) 6 8 g32 (all_append d32_1 (all_append d32_2 (all_append d32_3 (all_append d32_4 (all_append d32_5 (all_append d32_6 (all_append d32_7 d32_8))))))) (by decide +kernel)

def g33_1 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c431, 0x1c05010020180308c430, 0x1c0501002018252, 0x7014040080608c251, 0x7014040080600c251, 0x1c05010020180308c250, 0x70140400803018431, 0x1c050100200c0608c430, 0x7014040080308c261, 0x70140400803018261, 0x1c050100200c0608c260, 0x701404018030084c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_1 : ∀ m ∈ g33_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_1 all_nil (by decide +kernel)

def g33_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100600c0208c4c0, 0x701404018030099c1, 0x1c050100600c0208d9c0, 0x701404018030087c1, 0x1c050100600c0208c7c0, 0x701404018030099d1, 0x1c050100600c0208d9d0, 0x701402018030113a1, 0x1c050080600c0408d3a0, 0x701402018030119e1, 0x1c050080600c0408d9e0, 0x70140201803011561]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_2 : ∀ m ∈ g33_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_2 all_nil (by decide +kernel)

def g33_3 : List (ℕ × List ℕ) := decodeGroup [0x1c050080600c0408d560, 0x701402018030119f1, 0x1c050080600c0408d9f0, 0x70100201803015701, 0x1c040080600c0508d700, 0x70100201803015a01, 0x1c040080600c0508da00, 0x70100201803015881, 0x1c040080600c0508d880, 0x70100201803015a11, 0x1c040080600c0508da10, 0x5010020180301da21]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_3 : ∀ m ∈ g33_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_3 all_nil (by decide +kernel)

def g33_4 : List (ℕ × List ℕ) := decodeGroup [0x14040080600c0708da20, 0x5010020180301da31, 0x14040080600c0708da30, 0x5010020180301da41, 0x14040080600c0708da40, 0x5010020180301da51, 0x14040080600c0708da50, 0x1c050100208c0600c230, 0x1c050100208c242, 0x7014040082300c241, 0x70140400823018241, 0x1c050100208c0600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_4 : ∀ m ∈ g33_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_4 all_nil (by decide +kernel)

def g33_5 : List (ℕ × List ℕ) := decodeGroup [0x70140400823018251, 0x1c050100208c0600c250, 0x7014040082300c261, 0x1c050100208c0600c260, 0x1c050100608c0200c080, 0x1c050100608c0200c0a0, 0x1c050100608c0200c090, 0x1c050080608c0400c1b0, 0x1c050080608c0400c1c0, 0x1c050080608c0400c1d0, 0x1c050080608c0400c1e0, 0x701002018230141f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_5 : ∀ m ∈ g33_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_5 all_nil (by decide +kernel)

def g33_6 : List (ℕ × List ℕ) := decodeGroup [0x1c040080608c0500c1f0, 0x1c040080608c0500c200, 0x1c040080608c0500c210, 0x70100201823014221, 0x1c040080608c0500c220, 0x5010020182301c271, 0x14040080608c0700c270, 0x14040080608c0700c280, 0x14040080608c0700c290, 0x5010020182301c2a1, 0x14040080608c0700c2a0, 0x1c050100308c02018130]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_6 : ∀ m ∈ g33_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_6 all_nil (by decide +kernel)

def g33_7 : List (ℕ × List ℕ) := decodeGroup [0x1c050100308c02018140, 0x1c050100308c02018160, 0x1c050080308c040182f0, 0x1c050080308c04018300, 0x1c050080308c04018320, 0x1c050080308c04018310, 0x1c040080308c05018370, 0x1c040080308c05018380, 0x1c040080308c050183a0, 0x1c040080308c05018390, 0x14040080308c070183f0, 0x14040080308c07018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_7 : ∀ m ∈ g33_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_7 all_nil (by decide +kernel)

def g33_8 : List (ℕ × List ℕ) := decodeGroup [0x14040080308c07018410, 0x14040080308c07018420, 0x1c050180308c040080b0, 0x70140600c230080c1, 0x1c050180308c040080c0, 0x1c050180308c040080d0, 0x70140600c230080e1, 0x1c050180308c040080e0, 0x1c040180308c050080f0, 0x1c040180308c05008100, 0x1c040180308c05008120, 0x14040180308c07008170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_8 : ∀ m ∈ g33_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_8 all_nil (by decide +kernel)

def g33_9 : List (ℕ × List ℕ) := decodeGroup [0x14040180308c07008180, 0x14040180308c070081a0, 0x1c020180308c050102b0, 0x1c020180308c050102c0, 0x1c020180308c050102d0, 0x1c020180308c050102e0, 0x14020180308c07010330, 0x14020180308c07010340, 0x14020180308c07010350, 0x14020180308c07010360, 0x40080600c230143b1, 0x10020180308c070143b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_9 : ∀ m ∈ g33_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_9 all_nil (by decide +kernel)

def g33_10 : List (ℕ × List ℕ) := decodeGroup [0x10020180308c070143c0, 0x40080600c230143d1, 0x10020180308c070143d0, 0x10020180308c070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33_10 : ∀ m ∈ g33_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g33_10 all_nil (by decide +kernel)

def g33 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c232]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d33 : ∀ m ∈ g33, Dead 8 m.1 m.2 :=
  dead_group (g33_1 ++ (g33_2 ++ (g33_3 ++ (g33_4 ++ (g33_5 ++ (g33_6 ++ (g33_7 ++ (g33_8 ++ (g33_9 ++ g33_10))))))))) 6 8 g33 (all_append d33_1 (all_append d33_2 (all_append d33_3 (all_append d33_4 (all_append d33_5 (all_append d33_6 (all_append d33_7 (all_append d33_8 (all_append d33_9 d33_10))))))))) (by decide +kernel)

def g34_1 : List (ℕ × List ℕ) := decodeGroup [0x1c0501002090252, 0x1c0501002018252, 0x70140400806090251, 0x70140400806090431, 0x70140401802091a61, 0x701404018020905d1, 0x70140401802091a71, 0x701404018020906e1, 0x70140201804091a81, 0x70140201804091491, 0x70140201804091a91, 0x70140201804091661]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_1 : ∀ m ∈ g34_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_1 all_nil (by decide +kernel)

def g34_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0400806015aa2, 0x70100201805091aa1, 0x701002018050917d1, 0x70100201805091ab1, 0x1c0400806015962, 0x70100201805091961, 0x14040080601dac2, 0x50100201807091ac1, 0x50100201807091ad1, 0x50100201807091ae1, 0x14040080601daf2, 0x50100201807091af1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_2 : ∀ m ∈ g34_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_2 all_nil (by decide +kernel)

def g34_3 : List (ℕ × List ℕ) := decodeGroup [0x70140209004018301, 0x1c0500824010312, 0x70140209004018311, 0x70100209005018381, 0x70100209005018391, 0x1c05018240080c2, 0x701406090040080c1, 0x1c05018240080e2, 0x701406090040080e1, 0x70100609005008101, 0x70100609005008121, 0x700806090050102b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_3 : ∀ m ∈ g34_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_3 all_nil (by decide +kernel)

def g34_4 : List (ℕ × List ℕ) := decodeGroup [0x700806090050102c1, 0x50080609007010341, 0x400806090070143c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34_4 : ∀ m ∈ g34_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g34_4 all_nil (by decide +kernel)

def g34 : List (ℕ × List ℕ) := decodeGroup [0x1c0501002018243]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d34 : ∀ m ∈ g34, Dead 8 m.1 m.2 :=
  dead_group (g34_1 ++ (g34_2 ++ (g34_3 ++ g34_4))) 6 8 g34 (all_append d34_1 (all_append d34_2 (all_append d34_3 d34_4))) (by decide +kernel)

def g35_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400806090261, 0x7014040080600c261, 0x1c050100201803090260, 0x70140400806090431, 0x7014040080600c431, 0x1c050100201803090430, 0x70140400803090251, 0x70140400803018251, 0x1c050100200c06090250, 0x70140400803018431, 0x1c050100200c06090430, 0x70140401803009a61]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_1 : ∀ m ∈ g35_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_1 all_nil (by decide +kernel)

def g35_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100600c02091a60, 0x701404018030085d1, 0x1c050100600c020905d0, 0x70140401803009a71, 0x1c050100600c02091a70, 0x701404018030086e1, 0x1c050100600c020906e0, 0x70140201803011a81, 0x1c050080600c04091a80, 0x70140201803011491, 0x1c050080600c04091490, 0x70140201803011a91]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_2 : ∀ m ∈ g35_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_2 all_nil (by decide +kernel)

def g35_3 : List (ℕ × List ℕ) := decodeGroup [0x1c050080600c04091a90, 0x70140201803011661, 0x1c050080600c04091660, 0x70100201803015aa1, 0x1c040080600c05091aa0, 0x701002018030157d1, 0x1c040080600c050917d0, 0x70100201803015ab1, 0x1c040080600c05091ab0, 0x70100201803015961, 0x1c040080600c05091960, 0x5010020180301dac1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_3 : ∀ m ∈ g35_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_3 all_nil (by decide +kernel)

def g35_4 : List (ℕ × List ℕ) := decodeGroup [0x14040080600c07091ac0, 0x5010020180301dad1, 0x14040080600c07091ad0, 0x5010020180301dae1, 0x14040080600c07091ae0, 0x5010020180301daf1, 0x14040080600c07091af0, 0x70140400824018241, 0x1c05010020900600c240, 0x701402018240101c1, 0x1c05008060900400c1c0, 0x70100201824014201]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_4 : ∀ m ∈ g35_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_4 all_nil (by decide +kernel)

def g35_5 : List (ℕ × List ℕ) := decodeGroup [0x1c04008060900500c200, 0x5010020182401c281, 0x1404008060900700c280, 0x1c050080309004018300, 0x70140200c24010311, 0x1c050080309004018310, 0x1c040080309005018380, 0x1c040080309005018390, 0x70140600c240080c1, 0x1c0501803090040080c0, 0x70140600c240080e1, 0x1c0501803090040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_5 : ∀ m ∈ g35_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_5 all_nil (by decide +kernel)

def g35_6 : List (ℕ × List ℕ) := decodeGroup [0x1c040180309005008100, 0x1c040180309005008120, 0x1c0201803090050102b0, 0x1c0201803090050102c0, 0x14020180309007010340, 0x100201803090070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35_6 : ∀ m ∈ g35_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g35_6 all_nil (by decide +kernel)

def g35 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c242]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d35 : ∀ m ∈ g35, Dead 8 m.1 m.2 :=
  dead_group (g35_1 ++ (g35_2 ++ (g35_3 ++ (g35_4 ++ (g35_5 ++ g35_6))))) 6 8 g35 (all_append d35_1 (all_append d35_2 (all_append d35_3 (all_append d35_4 (all_append d35_5 d35_6))))) (by decide +kernel)

def g36_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400806094431, 0x1c0501002094242, 0x1c0501002018242, 0x70140400806094241, 0x701404018020944e1, 0x70140401802095b01, 0x701404018020947e1, 0x70140401802095b11, 0x701402018040953c1, 0x70140201804095b21, 0x70140201804095581, 0x70140201804095b31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_1 : ∀ m ∈ g36_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_1 all_nil (by decide +kernel)

def g36_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0400806015722, 0x70100201805095721, 0x70100201805095b41, 0x701002018050958a1, 0x1c0400806015b52, 0x70100201805095b51, 0x14040080601db62, 0x50100201807095b61, 0x50100201807095b71, 0x50100201807095b81, 0x14040080601db92, 0x50100201807095b91]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_2 : ∀ m ∈ g36_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_2 all_nil (by decide +kernel)

def g36_3 : List (ℕ × List ℕ) := decodeGroup [0x70140209404018301, 0x70140209404018311, 0x70100209405018381, 0x70100209405018391, 0x50100209407018401, 0x1c05018250080c2, 0x701406094040080c1, 0x1c05018250080e2, 0x701406094040080e1, 0x70100609405008101, 0x70100609405008121, 0x50100609407008181]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_3 : ∀ m ∈ g36_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_3 all_nil (by decide +kernel)

def g36_4 : List (ℕ × List ℕ) := decodeGroup [0x501006094070081a1, 0x700806094050102b1, 0x700806094050102c1, 0x50080609407010331, 0x50080609407010341, 0x1002018250143b2, 0x400806094070143b1, 0x400806094070143c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36_4 : ∀ m ∈ g36_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g36_4 all_nil (by decide +kernel)

def g36 : List (ℕ × List ℕ) := decodeGroup [0x1c0501002018253]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d36 : ∀ m ∈ g36, Dead 8 m.1 m.2 :=
  dead_group (g36_1 ++ (g36_2 ++ (g36_3 ++ g36_4))) 6 8 g36 (all_append d36_1 (all_append d36_2 (all_append d36_3 d36_4))) (by decide +kernel)

def g37_1 : List (ℕ × List ℕ) := decodeGroup [0x70140400806094431, 0x7014040080600c431, 0x1c050100201803094430, 0x70140400806094231, 0x7014040080600c231, 0x1c050100201803094230, 0x70140400803018431, 0x1c050100200c06094430, 0x70140400803094241, 0x70140400803018241, 0x1c050100200c06094240, 0x701404018030084e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_1 : ∀ m ∈ g37_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_1 all_nil (by decide +kernel)

def g37_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100600c020944e0, 0x70140401803009b01, 0x1c050100600c02095b00, 0x701404018030087e1, 0x1c050100600c020947e0, 0x70140401803009b11, 0x1c050100600c02095b10, 0x701402018030113c1, 0x1c050080600c040953c0, 0x70140201803011b21, 0x1c050080600c04095b20, 0x70140201803011581]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_2 : ∀ m ∈ g37_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_2 all_nil (by decide +kernel)

def g37_3 : List (ℕ × List ℕ) := decodeGroup [0x1c050080600c04095580, 0x70140201803011b31, 0x1c050080600c04095b30, 0x70100201803015721, 0x1c040080600c05095720, 0x70100201803015b41, 0x1c040080600c05095b40, 0x701002018030158a1, 0x1c040080600c050958a0, 0x70100201803015b51, 0x1c040080600c05095b50, 0x5010020180301db61]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_3 : ∀ m ∈ g37_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_3 all_nil (by decide +kernel)

def g37_4 : List (ℕ × List ℕ) := decodeGroup [0x14040080600c07095b60, 0x5010020180301db71, 0x14040080600c07095b70, 0x5010020180301db81, 0x14040080600c07095b80, 0x5010020180301db91, 0x14040080600c07095b90, 0x1c0501002094242, 0x7014040082500c241, 0x70140400825018241, 0x1c05010020940600c240, 0x70140400825018251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_4 : ∀ m ∈ g37_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_4 all_nil (by decide +kernel)

def g37_5 : List (ℕ × List ℕ) := decodeGroup [0x1c05010020940600c250, 0x70140401825008081, 0x1c05010060940200c080, 0x701404018250080a1, 0x1c05010060940200c0a0, 0x701402018250101c1, 0x1c05008060940400c1c0, 0x70100201825014201, 0x1c04008060940500c200, 0x5010020182501c281, 0x1404008060940700c280, 0x1c050080309404018300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_5 : ∀ m ∈ g37_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_5 all_nil (by decide +kernel)

def g37_6 : List (ℕ × List ℕ) := decodeGroup [0x1c050080309404018310, 0x1c040080309405018380, 0x1c040080309405018390, 0x14040080309407018400, 0x70140600c250080c1, 0x1c0501803094040080c0, 0x70140600c250080e1, 0x1c0501803094040080e0, 0x1c040180309405008100, 0x1c040180309405008120, 0x14040180309407008180, 0x140401803094070081a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_6 : ∀ m ∈ g37_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_6 all_nil (by decide +kernel)

def g37_7 : List (ℕ × List ℕ) := decodeGroup [0x1c0201803094050102b0, 0x1c0201803094050102c0, 0x14020180309407010330, 0x14020180309407010340, 0x40080600c250143b1, 0x100201803094070143b0, 0x100201803094070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37_7 : ∀ m ∈ g37_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g37_7 all_nil (by decide +kernel)

def g37 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c252]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d37 : ∀ m ∈ g37, Dead 8 m.1 m.2 :=
  dead_group (g37_1 ++ (g37_2 ++ (g37_3 ++ (g37_4 ++ (g37_5 ++ (g37_6 ++ g37_7)))))) 6 8 g37 (all_append d37_1 (all_append d37_2 (all_append d37_3 (all_append d37_4 (all_append d37_5 (all_append d37_6 d37_7)))))) (by decide +kernel)

def g38_1 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c431, 0x1c050100201803098430, 0x1c0501002018242, 0x70140400806098241, 0x7014040080600c241, 0x1c050100201803098240, 0x70140400803018431, 0x1c050100200c06098430, 0x70140400803098231, 0x70140400803018231, 0x1c050100200c06098230, 0x701404018030086c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_1 : ∀ m ∈ g38_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_1 all_nil (by decide +kernel)

def g38_2 : List (ℕ × List ℕ) := decodeGroup [0x1c050100600c020986c0, 0x70140401803009ba1, 0x1c050100600c02099ba0, 0x701404018030085f1, 0x1c050100600c020985f0, 0x70140401803009bb1, 0x1c050100600c02099bb0, 0x70140201803011641, 0x1c050080600c04099640, 0x70140201803011bc1, 0x1c050080600c04099bc0, 0x701402018030114b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_2 : ∀ m ∈ g38_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_2 all_nil (by decide +kernel)

def g38_3 : List (ℕ × List ℕ) := decodeGroup [0x1c050080600c040994b0, 0x70140201803011bd1, 0x1c050080600c04099bd0, 0x70100201803015941, 0x1c040080600c05099940, 0x70100201803015be1, 0x1c040080600c05099be0, 0x701002018030157f1, 0x1c040080600c050997f0, 0x70100201803015bf1, 0x1c040080600c05099bf0, 0x5010020180301dc01]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_3 : ∀ m ∈ g38_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_3 all_nil (by decide +kernel)

def g38_4 : List (ℕ × List ℕ) := decodeGroup [0x14040080600c07099c00, 0x5010020180301dc11, 0x14040080600c07099c10, 0x5010020180301dc21, 0x14040080600c07099c20, 0x5010020180301dc31, 0x14040080600c07099c30, 0x70140400826018241, 0x1c05010020980600c240, 0x1c0501002098252, 0x7014040082600c251, 0x70140400826018251]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_4 : ∀ m ∈ g38_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_4 all_nil (by decide +kernel)

def g38_5 : List (ℕ × List ℕ) := decodeGroup [0x1c05010020980600c250, 0x1c05010020980600c260, 0x1c05010060980200c080, 0x1c05010060980200c0a0, 0x1c05008060980400c1b0, 0x1c05008060980400c1c0, 0x1c05008060980400c1e0, 0x701002018260141f1, 0x1c04008060980500c1f0, 0x1c04008060980500c200, 0x70100201826014221, 0x1c04008060980500c220]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_5 : ∀ m ∈ g38_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_5 all_nil (by decide +kernel)

def g38_6 : List (ℕ × List ℕ) := decodeGroup [0x5010020182601c271, 0x1404008060980700c270, 0x1404008060980700c280, 0x5010020182601c2a1, 0x1404008060980700c2a0, 0x70140400c26008141, 0x1c050100309802018140, 0x1c050080309804018300, 0x70140200c26010311, 0x1c050080309804018310, 0x1c040080309805018380, 0x1c040080309805018390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_6 : ∀ m ∈ g38_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_6 all_nil (by decide +kernel)

def g38_7 : List (ℕ × List ℕ) := decodeGroup [0x14040080309807018400, 0x14040080309807018420, 0x70140600c260080c1, 0x1c0501803098040080c0, 0x70140600c260080e1, 0x1c0501803098040080e0, 0x1c040180309805008100, 0x1c040180309805008120, 0x14040180309807008180, 0x140401803098070081a0, 0x1c0201803098050102b0, 0x1c0201803098050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_7 : ∀ m ∈ g38_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_7 all_nil (by decide +kernel)

def g38_8 : List (ℕ × List ℕ) := decodeGroup [0x14020180309807010330, 0x14020180309807010340, 0x14020180309807010350, 0x40080600c260143b1, 0x100201803098070143b0, 0x100201803098070143c0, 0x40080600c260143d1, 0x100201803098070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38_8 : ∀ m ∈ g38_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g38_8 all_nil (by decide +kernel)

def g38 : List (ℕ × List ℕ) := decodeGroup [0x7014040080600c262]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d38 : ∀ m ∈ g38, Dead 8 m.1 m.2 :=
  dead_group (g38_1 ++ (g38_2 ++ (g38_3 ++ (g38_4 ++ (g38_5 ++ (g38_6 ++ (g38_7 ++ g38_8))))))) 6 8 g38 (all_append d38_1 (all_append d38_2 (all_append d38_3 (all_append d38_4 (all_append d38_5 (all_append d38_6 (all_append d38_7 d38_8))))))) (by decide +kernel)

def g39_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080709c431, 0x18050100209c2a2, 0x18050100201c2a2, 0x6014040080709c2a1, 0x60140401c0209c501, 0x60140401c0209dc41, 0x60140401c0209c801, 0x60140401c0209dc51, 0x60140201c0409d3e1, 0x60140201c0409dc61, 0x60140201c0409d5a1, 0x60140201c0409dc71]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_1 : ∀ m ∈ g39_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_1 all_nil (by decide +kernel)

def g39_2 : List (ℕ × List ℕ) := decodeGroup [0x180400807015742, 0x60100201c0509d741, 0x60100201c0509dc81, 0x60100201c0509d8c1, 0x180400807015c92, 0x60100201c0509dc91, 0x50100201c0609da21, 0x140400807019ca2, 0x50100201c0609dca1, 0x140400807019b62, 0x50100201c0609db61, 0x50100201c0609dcb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_2 : ∀ m ∈ g39_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_2 all_nil (by decide +kernel)

def g39_3 : List (ℕ × List ℕ) := decodeGroup [0x60140409c0201c181, 0x60140409c0201c1a1, 0x60140209c0401c331, 0x60140209c0401c341, 0x1804008270143b2, 0x60100209c0501c3b1, 0x60100209c0501c3c1, 0x50100209c0601c401, 0x50100209c0601c421, 0x180501c270080c2, 0x60140709c040080c1, 0x180501c270080e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_3 : ∀ m ∈ g39_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_3 all_nil (by decide +kernel)

def g39_4 : List (ℕ × List ℕ) := decodeGroup [0x60140709c040080e1, 0x60100709c05008101, 0x60100709c05008121, 0x60080709c050102b1, 0x60080709c050102c1, 0x50080709c06010301, 0x50080709c06010311, 0x40080709c06014381, 0x40080709c06014391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39_4 : ∀ m ∈ g39_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g39_4 all_nil (by decide +kernel)

def g39 : List (ℕ × List ℕ) := decodeGroup [0x18050100201c273]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d39 : ∀ m ∈ g39, Dead 8 m.1 m.2 :=
  dead_group (g39_1 ++ (g39_2 ++ (g39_3 ++ g39_4))) 6 8 g39 (all_append d39_1 (all_append d39_2 (all_append d39_3 d39_4))) (by decide +kernel)

def g40_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080709c431, 0x6014040080700c431, 0x18050100201c0309c430, 0x6014040080709c291, 0x6014040080700c291, 0x18050100201c0309c290, 0x6014040080301c431, 0x18050100200c0709c430, 0x6014040080309c2a1, 0x6014040080301c2a1, 0x18050100200c0709c2a0, 0x60140401c03008501]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_1 : ∀ m ∈ g40_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_1 all_nil (by decide +kernel)

def g40_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100700c0209c500, 0x60140401c03009c41, 0x18050100700c0209dc40, 0x60140401c03008801, 0x18050100700c0209c800, 0x60140401c03009c51, 0x18050100700c0209dc50, 0x60140201c030113e1, 0x18050080700c0409d3e0, 0x60140201c03011c61, 0x18050080700c0409dc60, 0x60140201c030115a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_2 : ∀ m ∈ g40_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_2 all_nil (by decide +kernel)

def g40_3 : List (ℕ × List ℕ) := decodeGroup [0x18050080700c0409d5a0, 0x60140201c03011c71, 0x18050080700c0409dc70, 0x60100201c03015741, 0x18040080700c0509d740, 0x60100201c03015c81, 0x18040080700c0509dc80, 0x60100201c030158c1, 0x18040080700c0509d8c0, 0x60100201c03015c91, 0x18040080700c0509dc90, 0x50100201c03019a21]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_3 : ∀ m ∈ g40_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_3 all_nil (by decide +kernel)

def g40_4 : List (ℕ × List ℕ) := decodeGroup [0x14040080700c0609da20, 0x50100201c03019ca1, 0x14040080700c0609dca0, 0x50100201c03019b61, 0x14040080700c0609db60, 0x50100201c03019cb1, 0x14040080700c0609dcb0, 0x6014040082701c271, 0x18050100209c0700c270, 0x18050100209c282, 0x6014040082700c281, 0x6014040082701c281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_4 : ∀ m ∈ g40_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_4 all_nil (by decide +kernel)

def g40_5 : List (ℕ × List ℕ) := decodeGroup [0x18050100209c0700c280, 0x60140401c27008081, 0x18050100709c0200c080, 0x60140401c270080a1, 0x18050100709c0200c0a0, 0x60140201c270101b1, 0x18050080709c0400c1b0, 0x60140201c270101c1, 0x18050080709c0400c1c0, 0x60100201c27014201, 0x18040080709c0500c200, 0x50100201c27018241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_5 : ∀ m ∈ g40_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_5 all_nil (by decide +kernel)

def g40_6 : List (ℕ × List ℕ) := decodeGroup [0x14040080709c0600c240, 0x50100201c27018251, 0x14040080709c0600c250, 0x18050100309c0201c180, 0x18050100309c0201c1a0, 0x18050080309c0401c330, 0x18050080309c0401c340, 0x60100200c270143b1, 0x18040080309c0501c3b0, 0x18040080309c0501c3c0, 0x14040080309c0601c400, 0x14040080309c0601c420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_6 : ∀ m ∈ g40_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_6 all_nil (by decide +kernel)

def g40_7 : List (ℕ × List ℕ) := decodeGroup [0x60140700c270080c1, 0x180501c0309c040080c0, 0x60140700c270080e1, 0x180501c0309c040080e0, 0x180401c0309c05008100, 0x180401c0309c05008120, 0x180201c0309c050102b0, 0x180201c0309c050102c0, 0x140201c0309c06010300, 0x140201c0309c06010310, 0x100201c0309c06014380, 0x100201c0309c06014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40_7 : ∀ m ∈ g40_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g40_7 all_nil (by decide +kernel)

def g40 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c272]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d40 : ∀ m ∈ g40, Dead 8 m.1 m.2 :=
  dead_group (g40_1 ++ (g40_2 ++ (g40_3 ++ (g40_4 ++ (g40_5 ++ (g40_6 ++ g40_7)))))) 6 8 g40 (all_append d40_1 (all_append d40_2 (all_append d40_3 (all_append d40_4 (all_append d40_5 (all_append d40_6 d40_7)))))) (by decide +kernel)

def g41_1 : List (ℕ × List ℕ) := decodeGroup [0x18050100201c2a2, 0x601404008070a02a1, 0x6014040080700c2a1, 0x18050100201c030a02a0, 0x6014040080700c431, 0x18050100201c030a0430, 0x601404008030a0291, 0x6014040080301c291, 0x18050100200c070a0290, 0x6014040080301c431, 0x18050100200c070a0430, 0x60140401c03009cc1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_1 : ∀ m ∈ g41_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_1 all_nil (by decide +kernel)

def g41_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100700c020a1cc0, 0x60140401c03008611, 0x18050100700c020a0610, 0x60140401c03009cd1, 0x18050100700c020a1cd0, 0x60140401c03008721, 0x18050100700c020a0720, 0x60140201c03011ce1, 0x18050080700c040a1ce0, 0x60140201c030114d1, 0x18050080700c040a14d0, 0x60140201c03011cf1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_2 : ∀ m ∈ g41_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_2 all_nil (by decide +kernel)

def g41_3 : List (ℕ × List ℕ) := decodeGroup [0x18050080700c040a1cf0, 0x60140201c030116a1, 0x18050080700c040a16a0, 0x60100201c03015d01, 0x18040080700c050a1d00, 0x60100201c03015811, 0x18040080700c050a1810, 0x60100201c03015d11, 0x18040080700c050a1d10, 0x60100201c030159a1, 0x18040080700c050a19a0, 0x50100201c03019d21]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_3 : ∀ m ∈ g41_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_3 all_nil (by decide +kernel)

def g41_4 : List (ℕ × List ℕ) := decodeGroup [0x14040080700c060a1d20, 0x50100201c03019ad1, 0x14040080700c060a1ad0, 0x50100201c03019d31, 0x14040080700c060a1d30, 0x50100201c03019c21, 0x14040080700c060a1c20, 0x1805010020a00700c280, 0x1805008070a00400c1c0, 0x1804008070a00500c200, 0x1805008030a00401c340, 0x1804008030a00501c3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_4 : ∀ m ∈ g41_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_4 all_nil (by decide +kernel)

def g41_5 : List (ℕ × List ℕ) := decodeGroup [0x60140700c280080c1, 0x180501c030a0040080c0, 0x60140700c280080e1, 0x180501c030a0040080e0, 0x180401c030a005008100, 0x180401c030a005008120, 0x180201c030a0050102b0, 0x180201c030a0050102c0, 0x140201c030a006010300, 0x140201c030a006010310, 0x100201c030a006014380, 0x100201c030a006014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41_5 : ∀ m ∈ g41_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g41_5 all_nil (by decide +kernel)

def g41 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c282]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d41 : ∀ m ∈ g41, Dead 8 m.1 m.2 :=
  dead_group (g41_1 ++ (g41_2 ++ (g41_3 ++ (g41_4 ++ g41_5)))) 6 8 g41 (all_append d41_1 (all_append d41_2 (all_append d41_3 (all_append d41_4 d41_5)))) (by decide +kernel)

def g42_1 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c431, 0x18050100201c030a4430, 0x18050100201c272, 0x601404008070a4271, 0x6014040080700c271, 0x18050100201c030a4270, 0x6014040080301c431, 0x18050100200c070a4430, 0x601404008030a4281, 0x6014040080301c281, 0x18050100200c070a4280, 0x60140401c03008521]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_1 : ∀ m ∈ g42_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_1 all_nil (by decide +kernel)

def g42_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100700c020a4520, 0x60140401c03009d41, 0x18050100700c020a5d40, 0x60140401c03008821, 0x18050100700c020a4820, 0x60140401c03009d51, 0x18050100700c020a5d50, 0x60140201c03011401, 0x18050080700c040a5400, 0x60140201c03011d61, 0x18050080700c040a5d60, 0x60140201c030115c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_2 : ∀ m ∈ g42_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_2 all_nil (by decide +kernel)

def g42_3 : List (ℕ × List ℕ) := decodeGroup [0x18050080700c040a55c0, 0x60140201c03011d71, 0x18050080700c040a5d70, 0x60100201c03015761, 0x18040080700c050a5760, 0x60100201c03015d81, 0x18040080700c050a5d80, 0x60100201c030158e1, 0x18040080700c050a58e0, 0x60100201c03015d91, 0x18040080700c050a5d90, 0x50100201c03019a41]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_3 : ∀ m ∈ g42_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_3 all_nil (by decide +kernel)

def g42_4 : List (ℕ × List ℕ) := decodeGroup [0x14040080700c060a5a40, 0x50100201c03019da1, 0x14040080700c060a5da0, 0x50100201c03019b81, 0x14040080700c060a5b80, 0x50100201c03019db1, 0x14040080700c060a5db0, 0x6014040082901c271, 0x1805010020a40700c270, 0x6014040082900c281, 0x1805010020a40700c280, 0x1805010020a40700c290]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_4 : ∀ m ∈ g42_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_4 all_nil (by decide +kernel)

def g42_5 : List (ℕ × List ℕ) := decodeGroup [0x1805010020a42a2, 0x6014040082900c2a1, 0x6014040082901c2a1, 0x1805010020a40700c2a0, 0x1805010070a40200c080, 0x1805010070a40200c0a0, 0x1805008070a40400c1b0, 0x1805008070a40400c1c0, 0x1805008070a40400c1e0, 0x60100201c290141f1, 0x1804008070a40500c1f0, 0x1804008070a40500c200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_5 : ∀ m ∈ g42_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_5 all_nil (by decide +kernel)

def g42_6 : List (ℕ × List ℕ) := decodeGroup [0x1804008070a40500c210, 0x60100201c29014221, 0x1804008070a40500c220, 0x50100201c29018241, 0x1404008070a40600c240, 0x50100201c29018251, 0x1404008070a40600c250, 0x1404008070a40600c260, 0x1805010030a40201c180, 0x1805010030a40201c1a0, 0x1805008030a40401c330, 0x1805008030a40401c340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_6 : ∀ m ∈ g42_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_6 all_nil (by decide +kernel)

def g42_7 : List (ℕ × List ℕ) := decodeGroup [0x1805008030a40401c350, 0x60100200c290143b1, 0x1804008030a40501c3b0, 0x1804008030a40501c3c0, 0x1804008030a40501c3e0, 0x60100200c290143d1, 0x1804008030a40501c3d0, 0x1404008030a40601c3f0, 0x1404008030a40601c400, 0x1404008030a40601c420, 0x60140700c290080c1, 0x180501c030a4040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_7 : ∀ m ∈ g42_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_7 all_nil (by decide +kernel)

def g42_8 : List (ℕ × List ℕ) := decodeGroup [0x60140700c290080e1, 0x180501c030a4040080e0, 0x180401c030a405008100, 0x180401c030a405008120, 0x140401c030a406008140, 0x140401c030a406008160, 0x180201c030a4050102b0, 0x180201c030a4050102c0, 0x180201c030a4050102d0, 0x140201c030a4060102f0, 0x140201c030a406010300, 0x140201c030a406010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_8 : ∀ m ∈ g42_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_8 all_nil (by decide +kernel)

def g42_9 : List (ℕ × List ℕ) := decodeGroup [0x100201c030a406014370, 0x100201c030a406014380, 0x100201c030a406014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42_9 : ∀ m ∈ g42_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g42_9 all_nil (by decide +kernel)

def g42 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c292]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d42 : ∀ m ∈ g42, Dead 8 m.1 m.2 :=
  dead_group (g42_1 ++ (g42_2 ++ (g42_3 ++ (g42_4 ++ (g42_5 ++ (g42_6 ++ (g42_7 ++ (g42_8 ++ g42_9)))))))) 6 8 g42 (all_append d42_1 (all_append d42_2 (all_append d42_3 (all_append d42_4 (all_append d42_5 (all_append d42_6 (all_append d42_7 (all_append d42_8 d42_9)))))))) (by decide +kernel)

def g43_1 : List (ℕ × List ℕ) := decodeGroup [0x601404008070a8431, 0x1805010020a8272, 0x18050100201c272, 0x601404008070a8271, 0x60140401c020a8701, 0x60140401c020a9dc1, 0x60140401c020a8631, 0x60140401c020a9dd1, 0x60140201c040a9681, 0x60140201c040a9de1, 0x60140201c040a94f1, 0x60140201c040a9df1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_1 : ∀ m ∈ g43_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_1 all_nil (by decide +kernel)

def g43_2 : List (ℕ × List ℕ) := decodeGroup [0x180400807015982, 0x60100201c050a9981, 0x60100201c050a9e01, 0x60100201c050a9831, 0x180400807015e12, 0x60100201c050a9e11, 0x50100201c060a9c01, 0x140400807019e22, 0x50100201c060a9e21, 0x140400807019af2, 0x50100201c060a9af1, 0x50100201c060a9e31]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_2 : ∀ m ∈ g43_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_2 all_nil (by decide +kernel)

def g43_3 : List (ℕ × List ℕ) := decodeGroup [0x6014040a80201c181, 0x6014040a80201c1a1, 0x6014020a80401c331, 0x6014020a80401c341, 0x6014020a80401c351, 0x18040082a0143b2, 0x6010020a80501c3b1, 0x6010020a80501c3c1, 0x18040082a0143d2, 0x6010020a80501c3d1, 0x5010020a80601c401, 0x5010020a80601c421]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_3 : ∀ m ∈ g43_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_3 all_nil (by decide +kernel)

def g43_4 : List (ℕ × List ℕ) := decodeGroup [0x180501c2a0080c2, 0x6014070a8040080c1, 0x180501c2a0080e2, 0x6014070a8040080e1, 0x6010070a805008101, 0x6010070a805008121, 0x6008070a8050102b1, 0x6008070a8050102c1, 0x5008070a806010301, 0x5008070a806010311, 0x4008070a806014381, 0x4008070a806014391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43_4 : ∀ m ∈ g43_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g43_4 all_nil (by decide +kernel)

def g43 : List (ℕ × List ℕ) := decodeGroup [0x18050100201c2a3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d43 : ∀ m ∈ g43, Dead 8 m.1 m.2 :=
  dead_group (g43_1 ++ (g43_2 ++ (g43_3 ++ g43_4))) 6 8 g43 (all_append d43_1 (all_append d43_2 (all_append d43_3 d43_4))) (by decide +kernel)

def g44_1 : List (ℕ × List ℕ) := decodeGroup [0x601404008070a8431, 0x6014040080700c431, 0x18050100201c030a8430, 0x601404008070a8281, 0x6014040080700c281, 0x18050100201c030a8280, 0x6014040080301c431, 0x18050100200c070a8430, 0x601404008030a8271, 0x6014040080301c271, 0x18050100200c070a8270, 0x60140401c03008701]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_1 : ∀ m ∈ g44_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_1 all_nil (by decide +kernel)

def g44_2 : List (ℕ × List ℕ) := decodeGroup [0x18050100700c020a8700, 0x60140401c03009dc1, 0x18050100700c020a9dc0, 0x60140401c03008631, 0x18050100700c020a8630, 0x60140401c03009dd1, 0x18050100700c020a9dd0, 0x60140201c03011681, 0x18050080700c040a9680, 0x60140201c03011de1, 0x18050080700c040a9de0, 0x60140201c030114f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_2 : ∀ m ∈ g44_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_2 all_nil (by decide +kernel)

def g44_3 : List (ℕ × List ℕ) := decodeGroup [0x18050080700c040a94f0, 0x60140201c03011df1, 0x18050080700c040a9df0, 0x60100201c03015981, 0x18040080700c050a9980, 0x60100201c03015e01, 0x18040080700c050a9e00, 0x60100201c03015831, 0x18040080700c050a9830, 0x60100201c03015e11, 0x18040080700c050a9e10, 0x50100201c03019c01]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_3 : ∀ m ∈ g44_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_3 all_nil (by decide +kernel)

def g44_4 : List (ℕ × List ℕ) := decodeGroup [0x14040080700c060a9c00, 0x50100201c03019e21, 0x14040080700c060a9e20, 0x50100201c03019af1, 0x14040080700c060a9af0, 0x50100201c03019e31, 0x14040080700c060a9e30, 0x1805010020a8272, 0x6014040082a00c271, 0x6014040082a01c271, 0x1805010020a80700c270, 0x6014040082a01c281]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_4 : ∀ m ∈ g44_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_4 all_nil (by decide +kernel)

def g44_5 : List (ℕ × List ℕ) := decodeGroup [0x1805010020a80700c280, 0x6014040082a01c2a1, 0x1805010020a80700c2a0, 0x60140401c2a008081, 0x1805010070a80200c080, 0x60140401c2a0080a1, 0x1805010070a80200c0a0, 0x60140201c2a0101b1, 0x1805008070a80400c1b0, 0x60140201c2a0101c1, 0x1805008070a80400c1c0, 0x60140201c2a0101e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_5 : ∀ m ∈ g44_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_5 all_nil (by decide +kernel)

def g44_6 : List (ℕ × List ℕ) := decodeGroup [0x1805008070a80400c1e0, 0x60100201c2a0141f1, 0x1804008070a80500c1f0, 0x60100201c2a014201, 0x1804008070a80500c200, 0x60100201c2a014221, 0x1804008070a80500c220, 0x50100201c2a018241, 0x1404008070a80600c240, 0x50100201c2a018251, 0x1404008070a80600c250, 0x1805010030a80201c180]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_6 : ∀ m ∈ g44_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_6 all_nil (by decide +kernel)

def g44_7 : List (ℕ × List ℕ) := decodeGroup [0x1805010030a80201c1a0, 0x1805008030a80401c330, 0x1805008030a80401c340, 0x1805008030a80401c350, 0x60100200c2a0143b1, 0x1804008030a80501c3b0, 0x1804008030a80501c3c0, 0x60100200c2a0143d1, 0x1804008030a80501c3d0, 0x1404008030a80601c400, 0x1404008030a80601c420, 0x60140700c2a0080c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_7 : ∀ m ∈ g44_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_7 all_nil (by decide +kernel)

def g44_8 : List (ℕ × List ℕ) := decodeGroup [0x180501c030a8040080c0, 0x60140700c2a0080e1, 0x180501c030a8040080e0, 0x180401c030a805008100, 0x180401c030a805008120, 0x180201c030a8050102b0, 0x180201c030a8050102c0, 0x140201c030a806010300, 0x140201c030a806010310, 0x100201c030a806014380, 0x100201c030a806014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44_8 : ∀ m ∈ g44_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g44_8 all_nil (by decide +kernel)

def g44 : List (ℕ × List ℕ) := decodeGroup [0x6014040080700c2a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d44 : ∀ m ∈ g44, Dead 8 m.1 m.2 :=
  dead_group (g44_1 ++ (g44_2 ++ (g44_3 ++ (g44_4 ++ (g44_5 ++ (g44_6 ++ (g44_7 ++ g44_8))))))) 6 8 g44 (all_append d44_1 (all_append d44_2 (all_append d44_3 (all_append d44_4 (all_append d44_5 (all_append d44_6 (all_append d44_7 d44_8))))))) (by decide +kernel)

def g45_1 : List (ℕ × List ℕ) := decodeGroup [0x70180300805010431, 0x1c0600c02014040ac430, 0x701803008050ac2d1, 0x701803008050102d1, 0x1c0600c02014040ac2d0, 0x70180300804014431, 0x1c0600c02010050ac430, 0x701803008040ac2e1, 0x701803008040142e1, 0x1c0600c02010050ac2e0, 0x70180301404008861, 0x1c0600c05010020ac860]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_1 : ∀ m ∈ g45_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_1 all_nil (by decide +kernel)

def g45_2 : List (ℕ × List ℕ) := decodeGroup [0x70180301404009e41, 0x1c0600c05010020ade40, 0x70180301404008b01, 0x1c0600c05010020acb00, 0x70180301404009e51, 0x1c0600c05010020ade50, 0x7018020140400d361, 0x1c0600805010030ad360, 0x7018020140400de61, 0x1c0600805010030ade60, 0x7018020140400d601, 0x1c0600805010030ad600]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_2 : ∀ m ∈ g45_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_2 all_nil (by decide +kernel)

def g45_3 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400de71, 0x1c0600805010030ade70, 0x700c0201404019e81, 0x1c0300805010060ade80, 0x700c0201404019e91, 0x1c0300805010060ade90, 0x700c0201404019ea1, 0x1c0300805010060adea0, 0x700c0201404019eb1, 0x1c0300805010060adeb0, 0x600c020140401dec1, 0x180300805010070adec0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_3 : ∀ m ∈ g45_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_3 all_nil (by decide +kernel)

def g45_4 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401ded1, 0x180300805010070aded0, 0x600c020140401dee1, 0x180300805010070adee0, 0x600c020140401def1, 0x180300805010070adef0, 0x1c0600c020ac050102b0, 0x1c0600c020ac2c2, 0x7018030082b0102c1, 0x7018030082b0142c1, 0x1c0600c020ac050102c0, 0x7018030142b0080c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_4 : ∀ m ∈ g45_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_4 all_nil (by decide +kernel)

def g45_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0600c050ac020100c0, 0x7018030142b0080e1, 0x1c0600c050ac020100e0, 0x1c06008050ac030101c0, 0x1c03008050ac06010300, 0x1803008050ac07010340, 0x1c0600c040ac02014100, 0x1c06008040ac03014200, 0x1c03008040ac06014380, 0x1803008040ac070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45_5 : ∀ m ∈ g45_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g45_5 all_nil (by decide +kernel)

def g45 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d45 : ∀ m ∈ g45, Dead 8 m.1 m.2 :=
  dead_group (g45_1 ++ (g45_2 ++ (g45_3 ++ (g45_4 ++ g45_5)))) 6 8 g45 (all_append d45_1 (all_append d45_2 (all_append d45_3 (all_append d45_4 d45_5)))) (by decide +kernel)

def g46_1 : List (ℕ × List ℕ) := decodeGroup [0x701803008050b02e1, 0x701803008050102e1, 0x1c0600c02014040b02e0, 0x70180300805010431, 0x1c0600c02014040b0430, 0x701803008040b02d1, 0x701803008040142d1, 0x1c0600c02010050b02d0, 0x70180300804014431, 0x1c0600c02010050b0430, 0x70180301404009f01, 0x1c0600c05010020b1f00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_1 : ∀ m ∈ g46_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_1 all_nil (by decide +kernel)

def g46_2 : List (ℕ × List ℕ) := decodeGroup [0x70180301404008951, 0x1c0600c05010020b0950, 0x70180301404009f11, 0x1c0600c05010020b1f10, 0x70180301404008a41, 0x1c0600c05010020b0a40, 0x1c0600805011f22, 0x701802014040b1f21, 0x7018020140400df21, 0x1c0600805010030b1f20, 0x7018020140400d451, 0x1c0600805010030b1450]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_2 : ∀ m ∈ g46_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_2 all_nil (by decide +kernel)

def g46_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0600805011f32, 0x701802014040b1f31, 0x7018020140400df31, 0x1c0600805010030b1f30, 0x7018020140400d541, 0x1c0600805010030b1540, 0x1c0300805011f42, 0x700c02014040b1f41, 0x700c0201404019f41, 0x1c0300805010060b1f40, 0x700c0201404019f51, 0x1c0300805010060b1f50]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_3 : ∀ m ∈ g46_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_3 all_nil (by decide +kernel)

def g46_4 : List (ℕ × List ℕ) := decodeGroup [0x1c0300805011f62, 0x700c02014040b1f61, 0x700c0201404019f61, 0x1c0300805010060b1f60, 0x700c0201404019f71, 0x1c0300805010060b1f70, 0x180300805011f82, 0x600c02014040b1f81, 0x600c020140401df81, 0x180300805010070b1f80, 0x600c020140401df91, 0x180300805010070b1f90]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_4 : ∀ m ∈ g46_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_4 all_nil (by decide +kernel)

def g46_5 : List (ℕ × List ℕ) := decodeGroup [0x180300805011fa2, 0x600c02014040b1fa1, 0x600c020140401dfa1, 0x180300805010070b1fa0, 0x600c020140401dfb1, 0x180300805010070b1fb0, 0x1c0600c020b0050102c0, 0x1c03008050b006010300, 0x1803008050b007010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46_5 : ∀ m ∈ g46_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g46_5 all_nil (by decide +kernel)

def g46 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d46 : ∀ m ∈ g46, Dead 8 m.1 m.2 :=
  dead_group (g46_1 ++ (g46_2 ++ (g46_3 ++ (g46_4 ++ g46_5)))) 6 8 g46 (all_append d46_1 (all_append d46_2 (all_append d46_3 (all_append d46_4 d46_5)))) (by decide +kernel)

def g47_1 : List (ℕ × List ℕ) := decodeGroup [0x70180300805010431, 0x1c0600c02014040b4430, 0x701803008050b42b1, 0x701803008050102b1, 0x1c0600c02014040b42b0, 0x70180300804014431, 0x1c0600c02010050b4430, 0x701803008040b42c1, 0x701803008040142c1, 0x1c0600c02010050b42c0, 0x70180301404008881, 0x1c0600c05010020b4880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_1 : ∀ m ∈ g47_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_1 all_nil (by decide +kernel)

def g47_2 : List (ℕ × List ℕ) := decodeGroup [0x70180301404009fc1, 0x1c0600c05010020b5fc0, 0x70180301404008b21, 0x1c0600c05010020b4b20, 0x70180301404009fd1, 0x1c0600c05010020b5fd0, 0x7018020140400d381, 0x1c0600805010030b5380, 0x1c0600805011fe2, 0x701802014040b5fe1, 0x7018020140400dfe1, 0x1c0600805010030b5fe0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_2 : ∀ m ∈ g47_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_2 all_nil (by decide +kernel)

def g47_3 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400d621, 0x1c0600805010030b5620, 0x1c0600805011ff2, 0x701802014040b5ff1, 0x7018020140400dff1, 0x1c0600805010030b5ff0, 0x700c020140401a001, 0x1c0300805010060b6000, 0x700c020140401a011, 0x1c0300805010060b6010, 0x700c020140401a021, 0x1c0300805010060b6020]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_3 : ∀ m ∈ g47_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_3 all_nil (by decide +kernel)

def g47_4 : List (ℕ × List ℕ) := decodeGroup [0x700c020140401a031, 0x1c0300805010060b6030, 0x600c020140401e041, 0x180300805010070b6040, 0x180300805012052, 0x600c02014040b6051, 0x600c020140401e051, 0x180300805010070b6050, 0x600c020140401e061, 0x180300805010070b6060, 0x180300805012072, 0x600c02014040b6071]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_4 : ∀ m ∈ g47_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_4 all_nil (by decide +kernel)

def g47_5 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401e071, 0x180300805010070b6070, 0x7018030082d0142b1, 0x1c0600c020b4050102b0, 0x7018030082d0102c1, 0x1c0600c020b4050102c0, 0x1c0600c020b4050102d0, 0x7018030142d0080c1, 0x1c0600c050b4020100c0, 0x7018030142d0080e1, 0x1c0600c050b4020100e0, 0x1c06008050b4030101b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_5 : ∀ m ∈ g47_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_5 all_nil (by decide +kernel)

def g47_6 : List (ℕ × List ℕ) := decodeGroup [0x1c06008050b4030101c0, 0x1c06008050b4030101e0, 0x1c03008050b4060102f0, 0x1c03008050b406010300, 0x1c03008050b406010310, 0x1803008050b407010330, 0x1803008050b407010340, 0x1803008050b407010350, 0x1c0600c040b402014100, 0x1c0600c040b402014120, 0x7018020102d0141f1, 0x1c06008040b4030141f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_6 : ∀ m ∈ g47_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_6 all_nil (by decide +kernel)

def g47_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06008040b403014200, 0x7018020102d014221, 0x1c06008040b403014220, 0x1c03008040b406014370, 0x1c03008040b406014380, 0x1c03008040b406014390, 0x600c020102d0143b1, 0x1803008040b4070143b0, 0x1803008040b4070143c0, 0x600c020102d0143d1, 0x1803008040b4070143d0, 0x1c06014040b403008080]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_7 : ∀ m ∈ g47_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_7 all_nil (by decide +kernel)

def g47_8 : List (ℕ × List ℕ) := decodeGroup [0x1c06014040b4030080a0, 0x1c03014040b406008140, 0x1c03014040b406008160, 0x1803014040b407008180, 0x1803014040b4070081a0, 0x7008050102d018241, 0x1c02014040b40600c240, 0x7008050102d018251, 0x1c02014040b40600c250, 0x1c02014040b40600c260, 0x6008050102d01c271, 0x1802014040b40700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_8 : ∀ m ∈ g47_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_8 all_nil (by decide +kernel)

def g47_9 : List (ℕ × List ℕ) := decodeGroup [0x1802014040b40700c280, 0x6008050102d01c2a1, 0x1802014040b40700c2a0, 0xc02014040b4070183f0, 0xc02014040b407018400, 0xc02014040b407018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47_9 : ∀ m ∈ g47_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g47_9 all_nil (by decide +kernel)

def g47 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d47 : ∀ m ∈ g47, Dead 8 m.1 m.2 :=
  dead_group (g47_1 ++ (g47_2 ++ (g47_3 ++ (g47_4 ++ (g47_5 ++ (g47_6 ++ (g47_7 ++ (g47_8 ++ g47_9)))))))) 6 8 g47 (all_append d47_1 (all_append d47_2 (all_append d47_3 (all_append d47_4 (all_append d47_5 (all_append d47_6 (all_append d47_7 (all_append d47_8 d47_9)))))))) (by decide +kernel)

def g48_1 : List (ℕ × List ℕ) := decodeGroup [0x70180300805010431, 0x1c0600c02014040b8430, 0x701803008050b82c1, 0x701803008050102c1, 0x1c0600c02014040b82c0, 0x70180300804014431, 0x1c0600c02010050b8430, 0x701803008040b82b1, 0x701803008040142b1, 0x1c0600c02010050b82b0, 0x70180301404008a21, 0x1c0600c05010020b8a20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_1 : ∀ m ∈ g48_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_1 all_nil (by decide +kernel)

def g48_2 : List (ℕ × List ℕ) := decodeGroup [0x7018030140400a081, 0x1c0600c05010020ba080, 0x70180301404008971, 0x1c0600c05010020b8970, 0x7018030140400a091, 0x1c0600c05010020ba090, 0x7018020140400d521, 0x1c0600805010030b9520, 0x7018020140400e0a1, 0x1c0600805010030ba0a0, 0x7018020140400d471, 0x1c0600805010030b9470]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_2 : ∀ m ∈ g48_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_2 all_nil (by decide +kernel)

def g48_3 : List (ℕ × List ℕ) := decodeGroup [0x7018020140400e0b1, 0x1c0600805010030ba0b0, 0x700c020140401a0c1, 0x1c0300805010060ba0c0, 0x700c020140401a0d1, 0x1c0300805010060ba0d0, 0x700c020140401a0e1, 0x1c0300805010060ba0e0, 0x700c020140401a0f1, 0x1c0300805010060ba0f0, 0x600c020140401e101, 0x180300805010070ba100]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_3 : ∀ m ∈ g48_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_3 all_nil (by decide +kernel)

def g48_4 : List (ℕ × List ℕ) := decodeGroup [0x600c020140401e111, 0x180300805010070ba110, 0x600c020140401e121, 0x180300805010070ba120, 0x600c020140401e131, 0x180300805010070ba130, 0x7018030082e0102b1, 0x1c0600c020b8050102b0, 0x7018030082e0142c1, 0x1c0600c020b8050102c0, 0x1c0600c020b82d2, 0x7018030082e0102d1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_4 : ∀ m ∈ g48_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_4 all_nil (by decide +kernel)

def g48_5 : List (ℕ × List ℕ) := decodeGroup [0x7018030082e0142d1, 0x1c0600c020b8050102d0, 0x1c0600c020b8050102e0, 0x7018030142e0080c1, 0x1c0600c050b8020100c0, 0x7018030142e0080e1, 0x1c0600c050b8020100e0, 0x1c06008050b8030101b0, 0x1c06008050b8030101c0, 0x1c06008050b8030101e0, 0x700c020142e0182f1, 0x1c03008050b8060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_5 : ∀ m ∈ g48_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_5 all_nil (by decide +kernel)

def g48_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008050b806010300, 0x1c03008050b806010310, 0x700c020142e018321, 0x1c03008050b806010320, 0x1803008050b807010330, 0x1803008050b807010340, 0x1803008050b807010350, 0x1803008050b807010360, 0x1c0600c040b8020140f0, 0x1c0600c040b802014100, 0x1c0600c040b802014120, 0x7018020102e0141f1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_6 : ∀ m ∈ g48_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_6 all_nil (by decide +kernel)

def g48_7 : List (ℕ × List ℕ) := decodeGroup [0x1c06008040b8030141f0, 0x1c06008040b803014200, 0x7018020102e014221, 0x1c06008040b803014220, 0x1c06008040b803014210, 0x1c03008040b806014370, 0x1c03008040b806014380, 0x1c03008040b806014390, 0x1803008040b83b2, 0x600c020102e0143b1, 0x600c020102e01c3b1, 0x1803008040b8070143b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_7 : ∀ m ∈ g48_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_7 all_nil (by decide +kernel)

def g48_8 : List (ℕ × List ℕ) := decodeGroup [0x1803008040b8070143c0, 0x600c020102e0143d1, 0x1803008040b8070143d0, 0x600c020102e01c3e1, 0x1803008040b8070143e0, 0x1c06014040b803008080, 0x1c06014040b803008090, 0x1c06014040b8030080a0, 0x1c03014040b806008130, 0x1c03014040b806008140, 0x1c03014040b806008160, 0x1803014040b807008170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_8 : ∀ m ∈ g48_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_8 all_nil (by decide +kernel)

def g48_9 : List (ℕ × List ℕ) := decodeGroup [0x1803014040b807008180, 0x1803014040b8070081a0, 0x7008050102e018241, 0x1c02014040b80600c240, 0x7008050102e018251, 0x1c02014040b80600c250, 0x1c02014040b80600c260, 0x6008050102e01c271, 0x1802014040b80700c270, 0x1802014040b80700c280, 0x1802014040b80700c290, 0x6008050102e01c2a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_9 : ∀ m ∈ g48_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_9 all_nil (by decide +kernel)

def g48_10 : List (ℕ × List ℕ) := decodeGroup [0x1802014040b80700c2a0, 0xc02014040b8070183f0, 0xc02014040b807018400, 0xc02014040b807018420]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48_10 : ∀ m ∈ g48_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g48_10 all_nil (by decide +kernel)

def g48 : List (ℕ × List ℕ) := decodeGroup [0x701803008050102e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d48 : ∀ m ∈ g48, Dead 8 m.1 m.2 :=
  dead_group (g48_1 ++ (g48_2 ++ (g48_3 ++ (g48_4 ++ (g48_5 ++ (g48_6 ++ (g48_7 ++ (g48_8 ++ (g48_9 ++ g48_10))))))))) 6 8 g48 (all_append d48_1 (all_append d48_2 (all_append d48_3 (all_append d48_4 (all_append d48_5 (all_append d48_6 (all_append d48_7 (all_append d48_8 (all_append d48_9 d48_10))))))))) (by decide +kernel)

def g49_1 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010431, 0x1c0500c02018040bc430, 0x701403008060bc311, 0x70140300806010311, 0x1c0500c02018040bc310, 0x70140300804018431, 0x1c0500c02010060bc430, 0x701403008040bc321, 0x70140300804018321, 0x1c0500c02010060bc320, 0x701403018040088a1, 0x1c0500c06010020bc8a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_1 : ∀ m ∈ g49_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_1 all_nil (by decide +kernel)

def g49_2 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c06012142, 0x701403018040be141, 0x7014030180400a141, 0x1c0500c06010020be140, 0x70140301804008b41, 0x1c0500c06010020bcb40, 0x1c0500c06012152, 0x701403018040be151, 0x7014030180400a151, 0x1c0500c06010020be150, 0x7014020180400d3a1, 0x1c0500806010030bd3a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_2 : ∀ m ∈ g49_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_2 all_nil (by decide +kernel)

def g49_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0500806012162, 0x701402018040be161, 0x7014020180400e161, 0x1c0500806010030be160, 0x7014020180400d641, 0x1c0500806010030bd640, 0x1c0500806012172, 0x701402018040be171, 0x7014020180400e171, 0x1c0500806010030be170, 0x700c0201804015e81, 0x1c0300806010050bde80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_3 : ∀ m ∈ g49_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_3 all_nil (by decide +kernel)

def g49_4 : List (ℕ × List ℕ) := decodeGroup [0x700c0201804016181, 0x1c0300806010050be180, 0x700c0201804016001, 0x1c0300806010050be000, 0x700c0201804016191, 0x1c0300806010050be190, 0x500c020180401e1a1, 0x140300806010070be1a0, 0x500c020180401e1b1, 0x140300806010070be1b0, 0x500c020180401e1c1, 0x140300806010070be1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_4 : ∀ m ∈ g49_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_4 all_nil (by decide +kernel)

def g49_5 : List (ℕ × List ℕ) := decodeGroup [0x500c020180401e1d1, 0x140300806010070be1d0, 0x1c0500c020bc060102f0, 0x1c0500c020bc302, 0x7014030082f010301, 0x7014030082f018301, 0x1c0500c020bc06010300, 0x7014030082f018311, 0x1c0500c020bc06010310, 0x7014030182f0080c1, 0x1c0500c060bc020100c0, 0x7014030182f0080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_5 : ∀ m ∈ g49_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_5 all_nil (by decide +kernel)

def g49_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c060bc020100e0, 0x1c05008060bc030101b0, 0x1c05008060bc030101c0, 0x1c05008060bc030101e0, 0x700c020182f0142b1, 0x1c03008060bc050102b0, 0x1c03008060bc050102c0, 0x1403008060bc07010330, 0x1403008060bc07010340, 0x1403008060bc07010350, 0x1c0500c040bc02018140, 0x1c0500c040bc02018160]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_6 : ∀ m ∈ g49_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_6 all_nil (by decide +kernel)

def g49_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040bc242, 0x7014020102f018241, 0x7014020102f00c241, 0x1c05008040bc03018240, 0x7014020102f00c261, 0x1c05008040bc03018260, 0x7014020102f018251, 0x1c05008040bc03018250, 0x700c020102f014371, 0x1c03008040bc05018370, 0x1c03008040bc05018380, 0x700c020102f014391]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_7 : ∀ m ∈ g49_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_7 all_nil (by decide +kernel)

def g49_8 : List (ℕ × List ℕ) := decodeGroup [0x1c03008040bc05018390, 0x500c020102f01c3f1, 0x1403008040bc070183f0, 0x1403008040bc07018400, 0x500c020102f01c421, 0x1403008040bc07018420, 0x1c05018040bc03008080, 0x1c05018040bc030080a0, 0x1c03018040bc05008100, 0x1c03018040bc05008120, 0x1403018040bc07008180, 0x1403018040bc070081a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_8 : ∀ m ∈ g49_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_8 all_nil (by decide +kernel)

def g49_9 : List (ℕ × List ℕ) := decodeGroup [0x7008060102f0141f1, 0x1c02018040bc0500c1f0, 0x1c02018040bc0500c200, 0x7008060102f014221, 0x1c02018040bc0500c220, 0x5008060102f01c271, 0x1402018040bc0700c270, 0x1402018040bc0700c280, 0x5008060102f01c2a1, 0x1402018040bc0700c2a0, 0x3008060102f0143b1, 0xc02018040bc070143b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_9 : ∀ m ∈ g49_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_9 all_nil (by decide +kernel)

def g49_10 : List (ℕ × List ℕ) := decodeGroup [0xc02018040bc070143c0, 0x3008060102f0143d1, 0xc02018040bc070143d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49_10 : ∀ m ∈ g49_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g49_10 all_nil (by decide +kernel)

def g49 : List (ℕ × List ℕ) := decodeGroup [0x701403008060102f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d49 : ∀ m ∈ g49, Dead 8 m.1 m.2 :=
  dead_group (g49_1 ++ (g49_2 ++ (g49_3 ++ (g49_4 ++ (g49_5 ++ (g49_6 ++ (g49_7 ++ (g49_8 ++ (g49_9 ++ g49_10))))))))) 6 8 g49 (all_append d49_1 (all_append d49_2 (all_append d49_3 (all_append d49_4 (all_append d49_5 (all_append d49_6 (all_append d49_7 (all_append d49_8 (all_append d49_9 d49_10))))))))) (by decide +kernel)

def g50_1 : List (ℕ × List ℕ) := decodeGroup [0x701403008060c0321, 0x70140300806010321, 0x1c0500c02018040c0320, 0x70140300806010431, 0x1c0500c02018040c0430, 0x701403008040c0311, 0x70140300804018311, 0x1c0500c02010060c0310, 0x70140300804018431, 0x1c0500c02010060c0430, 0x7014030180400a1e1, 0x1c0500c06010020c21e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_1 : ∀ m ∈ g50_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_1 all_nil (by decide +kernel)

def g50_2 : List (ℕ × List ℕ) := decodeGroup [0x70140301804008991, 0x1c0500c06010020c0990, 0x7014030180400a1f1, 0x1c0500c06010020c21f0, 0x70140301804008a81, 0x1c0500c06010020c0a80, 0x7014020180400e201, 0x1c0500806010030c2200, 0x7014020180400d491, 0x1c0500806010030c1490, 0x7014020180400e211, 0x1c0500806010030c2210]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_2 : ∀ m ∈ g50_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_2 all_nil (by decide +kernel)

def g50_3 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400d581, 0x1c0500806010030c1580, 0x700c0201804016221, 0x1c0300806010050c2220, 0x700c0201804015f51, 0x1c0300806010050c1f50, 0x700c0201804016231, 0x1c0300806010050c2230, 0x700c02018040160e1, 0x1c0300806010050c20e0, 0x500c020180401e241, 0x140300806010070c2240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_3 : ∀ m ∈ g50_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_3 all_nil (by decide +kernel)

def g50_4 : List (ℕ × List ℕ) := decodeGroup [0x500c020180401e251, 0x140300806010070c2250, 0x500c020180401e261, 0x140300806010070c2260, 0x500c020180401e271, 0x140300806010070c2270, 0x1c0500c020c006010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50_4 : ∀ m ∈ g50_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g50_4 all_nil (by decide +kernel)

def g50 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010302]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d50 : ∀ m ∈ g50, Dead 8 m.1 m.2 :=
  dead_group (g50_1 ++ (g50_2 ++ (g50_3 ++ g50_4))) 6 8 g50 (all_append d50_1 (all_append d50_2 (all_append d50_3 d50_4))) (by decide +kernel)

def g51_1 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010431, 0x1c0500c02018040c4430, 0x701403008060c42f1, 0x701403008060102f1, 0x1c0500c02018040c42f0, 0x70140300804018431, 0x1c0500c02010060c4430, 0x701403008040c4301, 0x70140300804018301, 0x1c0500c02010060c4300, 0x701403018040088c1, 0x1c0500c06010020c48c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_1 : ∀ m ∈ g51_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_1 all_nil (by decide +kernel)

def g51_2 : List (ℕ × List ℕ) := decodeGroup [0x7014030180400a281, 0x1c0500c06010020c6280, 0x70140301804008b61, 0x1c0500c06010020c4b60, 0x7014030180400a291, 0x1c0500c06010020c6290, 0x7014020180400d3c1, 0x1c0500806010030c53c0, 0x7014020180400e2a1, 0x1c0500806010030c62a0, 0x7014020180400d661, 0x1c0500806010030c5660]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_2 : ∀ m ∈ g51_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_2 all_nil (by decide +kernel)

def g51_3 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400e2b1, 0x1c0500806010030c62b0, 0x700c0201804015ea1, 0x1c0300806010050c5ea0, 0x700c02018040162c1, 0x1c0300806010050c62c0, 0x700c0201804016021, 0x1c0300806010050c6020, 0x700c02018040162d1, 0x1c0300806010050c62d0, 0x500c020180401e2e1, 0x140300806010070c62e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_3 : ∀ m ∈ g51_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_3 all_nil (by decide +kernel)

def g51_4 : List (ℕ × List ℕ) := decodeGroup [0x500c020180401e2f1, 0x140300806010070c62f0, 0x500c020180401e301, 0x140300806010070c6300, 0x500c020180401e311, 0x140300806010070c6310, 0x70140300831010301, 0x1c0500c020c406010300, 0x1c0500c020c406010310, 0x701403018310080c1, 0x1c0500c060c4020100c0, 0x701403018310080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_4 : ∀ m ∈ g51_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_4 all_nil (by decide +kernel)

def g51_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0500c060c4020100e0, 0x1c05008060c4030101c0, 0x1c03008060c4050102b0, 0x1c03008060c4050102c0, 0x1403008060c407010340, 0x1c03008040c405018380, 0x1c03018040c405008100, 0x1c03018040c405008120, 0x1c02018040c40500c200, 0xc02018040c4070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51_5 : ∀ m ∈ g51_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g51_5 all_nil (by decide +kernel)

def g51 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010312]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d51 : ∀ m ∈ g51, Dead 8 m.1 m.2 :=
  dead_group (g51_1 ++ (g51_2 ++ (g51_3 ++ (g51_4 ++ g51_5)))) 6 8 g51 (all_append d51_1 (all_append d51_2 (all_append d51_3 (all_append d51_4 d51_5)))) (by decide +kernel)

def g52_1 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010431, 0x1c0500c02018040c8430, 0x701403008060c8301, 0x70140300806010301, 0x1c0500c02018040c8300, 0x70140300804018431, 0x1c0500c02010060c8430, 0x701403008040c82f1, 0x701403008040182f1, 0x1c0500c02010060c82f0, 0x70140301804008a61, 0x1c0500c06010020c8a60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_1 : ∀ m ∈ g52_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_1 all_nil (by decide +kernel)

def g52_2 : List (ℕ × List ℕ) := decodeGroup [0x7014030180400a321, 0x1c0500c06010020ca320, 0x701403018040089b1, 0x1c0500c06010020c89b0, 0x7014030180400a331, 0x1c0500c06010020ca330, 0x7014020180400d561, 0x1c0500806010030c9560, 0x1c0500806012342, 0x701402018040ca341, 0x7014020180400e341, 0x1c0500806010030ca340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_2 : ∀ m ∈ g52_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_2 all_nil (by decide +kernel)

def g52_3 : List (ℕ × List ℕ) := decodeGroup [0x7014020180400d4b1, 0x1c0500806010030c94b0, 0x1c0500806012352, 0x701402018040ca351, 0x7014020180400e351, 0x1c0500806010030ca350, 0x700c02018040160c1, 0x1c0300806010050ca0c0, 0x700c0201804016361, 0x1c0300806010050ca360, 0x700c0201804015f71, 0x1c0300806010050c9f70]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_3 : ∀ m ∈ g52_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_3 all_nil (by decide +kernel)

def g52_4 : List (ℕ × List ℕ) := decodeGroup [0x700c0201804016371, 0x1c0300806010050ca370, 0x500c020180401e381, 0x140300806010070ca380, 0x500c020180401e391, 0x140300806010070ca390, 0x500c020180401e3a1, 0x140300806010070ca3a0, 0x500c020180401e3b1, 0x140300806010070ca3b0, 0x701403008320102f1, 0x1c0500c020c8060102f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_4 : ∀ m ∈ g52_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_4 all_nil (by decide +kernel)

def g52_5 : List (ℕ × List ℕ) := decodeGroup [0x70140300832018301, 0x1c0500c020c806010300, 0x1c0500c020c8312, 0x70140300832010311, 0x70140300832018311, 0x1c0500c020c806010310, 0x1c0500c020c806010320, 0x701403018320080c1, 0x1c0500c060c8020100c0, 0x701403018320080e1, 0x1c0500c060c8020100e0, 0x1c05008060c8030101b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_5 : ∀ m ∈ g52_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_5 all_nil (by decide +kernel)

def g52_6 : List (ℕ × List ℕ) := decodeGroup [0x1c05008060c8030101c0, 0x1c05008060c8030101e0, 0x700c02018320142b1, 0x1c03008060c8050102b0, 0x1c03008060c8050102c0, 0x1c03008060c8050102d0, 0x1403008060c807010330, 0x1403008060c807010340, 0x1403008060c807010350, 0x1c0500c040c802018140, 0x1c0500c040c802018160, 0x70140201032018241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_6 : ∀ m ∈ g52_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_6 all_nil (by decide +kernel)

def g52_7 : List (ℕ × List ℕ) := decodeGroup [0x1c05008040c803018240, 0x1c05008040c803018260, 0x70140201032018251, 0x1c05008040c803018250, 0x1c03008040c805018370, 0x1c03008040c805018380, 0x1c03008040c805018390, 0x1403008040c8070183f0, 0x1403008040c807018400, 0x1403008040c807018420, 0x1c05018040c803008080, 0x1c05018040c8030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_7 : ∀ m ∈ g52_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_7 all_nil (by decide +kernel)

def g52_8 : List (ℕ × List ℕ) := decodeGroup [0x1c03018040c805008100, 0x1c03018040c805008120, 0x1403018040c807008180, 0x1403018040c8070081a0, 0x700806010320141f1, 0x1c02018040c80500c1f0, 0x1c02018040c80500c200, 0x1c02018040c80500c210, 0x70080601032014221, 0x1c02018040c80500c220, 0x5008060103201c271, 0x1402018040c80700c270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_8 : ∀ m ∈ g52_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_8 all_nil (by decide +kernel)

def g52_9 : List (ℕ × List ℕ) := decodeGroup [0x1402018040c80700c280, 0x1402018040c80700c290, 0x5008060103201c2a1, 0x1402018040c80700c2a0, 0x300806010320143b1, 0xc02018040c8070143b0, 0xc02018040c8070143c0, 0x300806010320143d1, 0xc02018040c8070143d0, 0xc02018040c8070143e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52_9 : ∀ m ∈ g52_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g52_9 all_nil (by decide +kernel)

def g52 : List (ℕ × List ℕ) := decodeGroup [0x70140300806010322]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d52 : ∀ m ∈ g52, Dead 8 m.1 m.2 :=
  dead_group (g52_1 ++ (g52_2 ++ (g52_3 ++ (g52_4 ++ (g52_5 ++ (g52_6 ++ (g52_7 ++ (g52_8 ++ g52_9)))))))) 6 8 g52 (all_append d52_1 (all_append d52_2 (all_append d52_3 (all_append d52_4 (all_append d52_5 (all_append d52_6 (all_append d52_7 (all_append d52_8 d52_9)))))))) (by decide +kernel)

def g53_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010431, 0x180500c0201c040cc430, 0x601403008070cc351, 0x60140300807010351, 0x180500c0201c040cc350, 0x6014030080401c431, 0x180500c02010070cc430, 0x601403008040cc361, 0x6014030080401c361, 0x180500c02010070cc360, 0x60140301c040088e1, 0x180500c07010020cc8e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_1 : ∀ m ∈ g53_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_1 all_nil (by decide +kernel)

def g53_2 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a3c1, 0x180500c07010020ce3c0, 0x60140301c04008b81, 0x180500c07010020ccb80, 0x60140301c0400a3d1, 0x180500c07010020ce3d0, 0x60140201c0400d3e1, 0x180500807010030cd3e0, 0x60140201c0400e3e1, 0x180500807010030ce3e0, 0x60140201c0400d681, 0x180500807010030cd680]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_2 : ∀ m ∈ g53_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_2 all_nil (by decide +kernel)

def g53_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400e3f1, 0x180500807010030ce3f0, 0x600c0201c04015ec1, 0x180300807010050cdec0, 0x600c0201c04016401, 0x180300807010050ce400, 0x600c0201c04016041, 0x180300807010050ce040, 0x600c0201c04016411, 0x180300807010050ce410, 0x500c0201c0401a1a1, 0x140300807010060ce1a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_3 : ∀ m ∈ g53_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_3 all_nil (by decide +kernel)

def g53_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a421, 0x140300807010060ce420, 0x500c0201c0401a2e1, 0x140300807010060ce2e0, 0x500c0201c0401a431, 0x140300807010060ce430, 0x180500c020cc07010330, 0x180500c020cc342, 0x60140300833010341, 0x6014030083301c341, 0x180500c020cc07010340, 0x60140301c330080c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_4 : ∀ m ∈ g53_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_4 all_nil (by decide +kernel)

def g53_5 : List (ℕ × List ℕ) := decodeGroup [0x180500c070cc020100c0, 0x60140301c330080e1, 0x180500c070cc020100e0, 0x1805008070cc030101c0, 0x1803008070cc050102b0, 0x1803008070cc050102c0, 0x1403008070cc06010300, 0x1403008070cc06010310, 0x180500c040cc0201c180, 0x180500c040cc0201c1a0, 0x1805008040cc0301c280, 0x1803008040cc0501c3c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_5 : ∀ m ∈ g53_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_5 all_nil (by decide +kernel)

def g53_6 : List (ℕ × List ℕ) := decodeGroup [0x1403008040cc0601c400, 0x180301c040cc05008100, 0x180301c040cc05008120, 0x180201c040cc0500c200, 0x50080701033018241, 0x140201c040cc0600c240, 0xc0201c040cc06014380, 0xc0201c040cc06014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53_6 : ∀ m ∈ g53_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g53_6 all_nil (by decide +kernel)

def g53 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010332]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d53 : ∀ m ∈ g53, Dead 8 m.1 m.2 :=
  dead_group (g53_1 ++ (g53_2 ++ (g53_3 ++ (g53_4 ++ (g53_5 ++ g53_6))))) 6 8 g53 (all_append d53_1 (all_append d53_2 (all_append d53_3 (all_append d53_4 (all_append d53_5 d53_6))))) (by decide +kernel)

def g54_1 : List (ℕ × List ℕ) := decodeGroup [0x601403008070d0361, 0x60140300807010361, 0x180500c0201c040d0360, 0x60140300807010431, 0x180500c0201c040d0430, 0x601403008040d0351, 0x6014030080401c351, 0x180500c02010070d0350, 0x6014030080401c431, 0x180500c02010070d0430, 0x60140301c0400a441, 0x180500c07010020d2440]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_1 : ∀ m ∈ g54_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_1 all_nil (by decide +kernel)

def g54_2 : List (ℕ × List ℕ) := decodeGroup [0x60140301c040089d1, 0x180500c07010020d09d0, 0x60140301c0400a451, 0x180500c07010020d2450, 0x60140301c04008ac1, 0x180500c07010020d0ac0, 0x180500807012462, 0x60140201c040d2461, 0x60140201c0400e461, 0x180500807010030d2460, 0x60140201c0400d4d1, 0x180500807010030d14d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_2 : ∀ m ∈ g54_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_2 all_nil (by decide +kernel)

def g54_3 : List (ℕ × List ℕ) := decodeGroup [0x180500807012472, 0x60140201c040d2471, 0x60140201c0400e471, 0x180500807010030d2470, 0x60140201c0400d5c1, 0x180500807010030d15c0, 0x600c0201c04016481, 0x180300807010050d2480, 0x600c0201c04015f91, 0x180300807010050d1f90, 0x600c0201c04016491, 0x180300807010050d2490]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_3 : ∀ m ∈ g54_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_3 all_nil (by decide +kernel)

def g54_4 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c04016121, 0x180300807010050d2120, 0x1403008070124a2, 0x500c0201c040d24a1, 0x500c0201c0401a4a1, 0x140300807010060d24a0, 0x500c0201c0401a251, 0x140300807010060d2250, 0x1403008070124b2, 0x500c0201c040d24b1, 0x500c0201c0401a4b1, 0x140300807010060d24b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_4 : ∀ m ∈ g54_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_4 all_nil (by decide +kernel)

def g54_5 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a3a1, 0x140300807010060d23a0, 0x180500c020d007010340, 0x1403008070d006010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54_5 : ∀ m ∈ g54_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g54_5 all_nil (by decide +kernel)

def g54 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010342]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d54 : ∀ m ∈ g54, Dead 8 m.1 m.2 :=
  dead_group (g54_1 ++ (g54_2 ++ (g54_3 ++ (g54_4 ++ g54_5)))) 6 8 g54 (all_append d54_1 (all_append d54_2 (all_append d54_3 (all_append d54_4 d54_5)))) (by decide +kernel)

def g55_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010431, 0x180500c0201c040d4430, 0x601403008070d4331, 0x60140300807010331, 0x180500c0201c040d4330, 0x6014030080401c431, 0x180500c02010070d4430, 0x601403008040d4341, 0x6014030080401c341, 0x180500c02010070d4340, 0x60140301c04008901, 0x180500c07010020d4900]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_1 : ∀ m ∈ g55_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_1 all_nil (by decide +kernel)

def g55_2 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a4c1, 0x180500c07010020d64c0, 0x60140301c04008ba1, 0x180500c07010020d4ba0, 0x60140301c0400a4d1, 0x180500c07010020d64d0, 0x60140201c0400d401, 0x180500807010030d5400, 0x1805008070124e2, 0x60140201c040d64e1, 0x60140201c0400e4e1, 0x180500807010030d64e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_2 : ∀ m ∈ g55_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_2 all_nil (by decide +kernel)

def g55_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400d6a1, 0x180500807010030d56a0, 0x1805008070124f2, 0x60140201c040d64f1, 0x60140201c0400e4f1, 0x180500807010030d64f0, 0x600c0201c04015ee1, 0x180300807010050d5ee0, 0x180300807012502, 0x600c0201c040d6501, 0x600c0201c04016501, 0x180300807010050d6500]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_3 : ∀ m ∈ g55_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_3 all_nil (by decide +kernel)

def g55_4 : List (ℕ × List ℕ) := decodeGroup [0x600c0201c04016061, 0x180300807010050d6060, 0x180300807012512, 0x600c0201c040d6511, 0x600c0201c04016511, 0x180300807010050d6510, 0x500c0201c0401a1c1, 0x140300807010060d61c0, 0x500c0201c0401a521, 0x140300807010060d6520, 0x500c0201c0401a301, 0x140300807010060d6300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_4 : ∀ m ∈ g55_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_4 all_nil (by decide +kernel)

def g55_5 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a531, 0x140300807010060d6530, 0x6014030083501c331, 0x180500c020d407010330, 0x60140300835010341, 0x180500c020d407010340, 0x180500c020d407010350, 0x60140301c350080c1, 0x180500c070d4020100c0, 0x60140301c350080e1, 0x180500c070d4020100e0, 0x1805008070d4030101b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_5 : ∀ m ∈ g55_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_5 all_nil (by decide +kernel)

def g55_6 : List (ℕ × List ℕ) := decodeGroup [0x1805008070d4030101c0, 0x1805008070d4030101e0, 0x1803008070d4050102b0, 0x1803008070d4050102c0, 0x1403008070d406010300, 0x1403008070d406010310, 0x180500c040d40201c180, 0x180500c040d40201c1a0, 0x6014020103501c271, 0x1805008040d40301c270, 0x1805008040d40301c280, 0x600c02010350143b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_6 : ∀ m ∈ g55_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_6 all_nil (by decide +kernel)

def g55_7 : List (ℕ × List ℕ) := decodeGroup [0x1803008040d40501c3b0, 0x1803008040d40501c3c0, 0x1403008040d40601c400, 0x1403008040d40601c420, 0x180501c040d403008080, 0x180501c040d4030080a0, 0x180301c040d405008100, 0x180301c040d405008120, 0x600807010350141f1, 0x180201c040d40500c1f0, 0x180201c040d40500c200, 0x60080701035014221]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_7 : ∀ m ∈ g55_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_7 all_nil (by decide +kernel)

def g55_8 : List (ℕ × List ℕ) := decodeGroup [0x180201c040d40500c220, 0x50080701035018241, 0x140201c040d40600c240, 0x50080701035018251, 0x140201c040d40600c250, 0xc0201c040d406014380, 0xc0201c040d406014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55_8 : ∀ m ∈ g55_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g55_8 all_nil (by decide +kernel)

def g55 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010352]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d55 : ∀ m ∈ g55, Dead 8 m.1 m.2 :=
  dead_group (g55_1 ++ (g55_2 ++ (g55_3 ++ (g55_4 ++ (g55_5 ++ (g55_6 ++ (g55_7 ++ g55_8))))))) 6 8 g55 (all_append d55_1 (all_append d55_2 (all_append d55_3 (all_append d55_4 (all_append d55_5 (all_append d55_6 (all_append d55_7 d55_8))))))) (by decide +kernel)

def g56_1 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010431, 0x180500c0201c040d8430, 0x601403008070d8341, 0x60140300807010341, 0x180500c0201c040d8340, 0x6014030080401c431, 0x180500c02010070d8430, 0x601403008040d8331, 0x6014030080401c331, 0x180500c02010070d8330, 0x60140301c04008aa1, 0x180500c07010020d8aa0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_1 : ∀ m ∈ g56_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_1 all_nil (by decide +kernel)

def g56_2 : List (ℕ × List ℕ) := decodeGroup [0x60140301c0400a541, 0x180500c07010020da540, 0x60140301c040089f1, 0x180500c07010020d89f0, 0x60140301c0400a551, 0x180500c07010020da550, 0x60140201c0400d5a1, 0x180500807010030d95a0, 0x60140201c0400e561, 0x180500807010030da560, 0x60140201c0400d4f1, 0x180500807010030d94f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_2 : ∀ m ∈ g56_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_2 all_nil (by decide +kernel)

def g56_3 : List (ℕ × List ℕ) := decodeGroup [0x60140201c0400e571, 0x180500807010030da570, 0x600c0201c04016101, 0x180300807010050da100, 0x600c0201c04016581, 0x180300807010050da580, 0x600c0201c04015fb1, 0x180300807010050d9fb0, 0x600c0201c04016591, 0x180300807010050da590, 0x500c0201c0401a381, 0x140300807010060da380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_3 : ∀ m ∈ g56_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_3 all_nil (by decide +kernel)

def g56_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c0401a5a1, 0x140300807010060da5a0, 0x500c0201c0401a271, 0x140300807010060da270, 0x500c0201c0401a5b1, 0x140300807010060da5b0, 0x60140300836010331, 0x180500c020d807010330, 0x6014030083601c341, 0x180500c020d807010340, 0x180500c020d8352, 0x60140300836010351]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_4 : ∀ m ∈ g56_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_4 all_nil (by decide +kernel)

def g56_5 : List (ℕ × List ℕ) := decodeGroup [0x6014030083601c351, 0x180500c020d807010350, 0x180500c020d807010360, 0x60140301c360080c1, 0x180500c070d8020100c0, 0x60140301c360080e1, 0x180500c070d8020100e0, 0x1805008070d8030101b0, 0x1805008070d8030101c0, 0x1805008070d8030101e0, 0x1803008070d8050102b0, 0x1803008070d8050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_5 : ∀ m ∈ g56_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_5 all_nil (by decide +kernel)

def g56_6 : List (ℕ × List ℕ) := decodeGroup [0x1803008070d8050102d0, 0x1403008070d8060102f0, 0x1403008070d806010300, 0x1403008070d806010310, 0x1403008070d806010320, 0x180500c040d80201c180, 0x180500c040d80201c1a0, 0x6014020103601c271, 0x1805008040d80301c270, 0x1805008040d80301c280, 0x6014020103601c2a1, 0x1805008040d80301c2a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_6 : ∀ m ∈ g56_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_6 all_nil (by decide +kernel)

def g56_7 : List (ℕ × List ℕ) := decodeGroup [0x1805008040d80301c290, 0x600c02010360143b1, 0x1803008040d80501c3b0, 0x1803008040d80501c3c0, 0x1803008040d80501c3e0, 0x600c02010360143d1, 0x1803008040d80501c3d0, 0x1403008040d80601c3f0, 0x1403008040d80601c400, 0x1403008040d80601c420, 0x180501c040d803008080, 0x180501c040d8030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_7 : ∀ m ∈ g56_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_7 all_nil (by decide +kernel)

def g56_8 : List (ℕ × List ℕ) := decodeGroup [0x180301c040d805008100, 0x180301c040d805008120, 0x140301c040d806008140, 0x140301c040d806008160, 0x600807010360141f1, 0x180201c040d80500c1f0, 0x180201c040d80500c200, 0x180201c040d80500c210, 0x60080701036014221, 0x180201c040d80500c220, 0x50080701036018241, 0x140201c040d80600c240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_8 : ∀ m ∈ g56_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_8 all_nil (by decide +kernel)

def g56_9 : List (ℕ × List ℕ) := decodeGroup [0x50080701036018251, 0x140201c040d80600c250, 0x140201c040d80600c260, 0xc0201c040d806014370, 0xc0201c040d806014380, 0xc0201c040d806014390]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56_9 : ∀ m ∈ g56_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g56_9 all_nil (by decide +kernel)

def g56 : List (ℕ × List ℕ) := decodeGroup [0x60140300807010362]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d56 : ∀ m ∈ g56, Dead 8 m.1 m.2 :=
  dead_group (g56_1 ++ (g56_2 ++ (g56_3 ++ (g56_4 ++ (g56_5 ++ (g56_6 ++ (g56_7 ++ (g56_8 ++ g56_9)))))))) 6 8 g56 (all_append d56_1 (all_append d56_2 (all_append d56_3 (all_append d56_4 (all_append d56_5 (all_append d56_6 (all_append d56_7 (all_append d56_8 d56_9)))))))) (by decide +kernel)

def g57_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014431, 0x1c0400c02018050dc430, 0x701003008060dc391, 0x70100300806014391, 0x1c0400c02018050dc390, 0x70100300805018431, 0x1c0400c02014060dc430, 0x701003008050dc3a1, 0x701003008050183a1, 0x1c0400c02014060dc3a0, 0x70100301805008c01, 0x1c0400c06014020dcc00]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_1 : ∀ m ∈ g57_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_1 all_nil (by decide +kernel)

def g57_2 : List (ℕ × List ℕ) := decodeGroup [0x7010030180500a5c1, 0x1c0400c06014020de5c0, 0x70100301805008e41, 0x1c0400c06014020dce40, 0x7010030180500a5d1, 0x1c0400c06014020de5d0, 0x7010020180500d701, 0x1c0400806014030dd700, 0x1c04008060165e2, 0x701002018050de5e1, 0x7010020180500e5e1, 0x1c0400806014030de5e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_2 : ∀ m ∈ g57_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_2 all_nil (by decide +kernel)

def g57_3 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500d941, 0x1c0400806014030dd940, 0x1c04008060165f2, 0x701002018050de5f1, 0x7010020180500e5f1, 0x1c0400806014030de5f0, 0x700c0201805011e81, 0x1c0300806014040dde80, 0x700c0201805012601, 0x1c0300806014040de600, 0x700c02018050120c1, 0x1c0300806014040de0c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_3 : ∀ m ∈ g57_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_3 all_nil (by decide +kernel)

def g57_4 : List (ℕ × List ℕ) := decodeGroup [0x700c0201805012611, 0x1c0300806014040de610, 0x400c020180501e621, 0x100300806014070de620, 0x400c020180501e631, 0x100300806014070de630, 0x400c020180501e641, 0x100300806014070de640, 0x400c020180501e651, 0x100300806014070de650, 0x1c0400c020dc06014370, 0x1c0400c020dc382]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_4 : ∀ m ∈ g57_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_4 all_nil (by decide +kernel)

def g57_5 : List (ℕ × List ℕ) := decodeGroup [0x70100300837014381, 0x70100300837018381, 0x1c0400c020dc06014380, 0x70100300837018391, 0x1c0400c020dc06014390, 0x1c0400c060dc02014100, 0x1c0400c060dc02014120, 0x701002018370141f1, 0x1c04008060dc030141f0, 0x1c04008060dc03014200, 0x70100201837014221, 0x1c04008060dc03014220]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_5 : ∀ m ∈ g57_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_5 all_nil (by decide +kernel)

def g57_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060dc040142b0, 0x1c03008060dc040142c0, 0x400c02018370143b1, 0x1003008060dc070143b0, 0x1003008060dc070143c0, 0x400c02018370143d1, 0x1003008060dc070143d0, 0x70100301437008141, 0x1c0400c050dc02018140, 0x70100201437018241, 0x1c04008050dc03018240, 0x1c04008050dc03018260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_6 : ∀ m ∈ g57_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_6 all_nil (by decide +kernel)

def g57_7 : List (ℕ × List ℕ) := decodeGroup [0x70100201437018251, 0x1c04008050dc03018250, 0x1c03008050dc04018300, 0x700c0201437010311, 0x1c03008050dc04018310, 0x1003008050dc070183f0, 0x1003008050dc07018400, 0x1003008050dc07018420, 0x1c04018050dc03008080, 0x1c04018050dc030080a0, 0x700c06014370080c1, 0x1c03018050dc040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_7 : ∀ m ∈ g57_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_7 all_nil (by decide +kernel)

def g57_8 : List (ℕ × List ℕ) := decodeGroup [0x700c06014370080e1, 0x1c03018050dc040080e0, 0x1003018050dc07008180, 0x1003018050dc070081a0, 0x1c02018050dc0400c1b0, 0x1c02018050dc0400c1c0, 0x1c02018050dc0400c1e0, 0x4008060143701c271, 0x1002018050dc0700c270, 0x1002018050dc0700c280, 0x4008060143701c2a1, 0x1002018050dc0700c2a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_8 : ∀ m ∈ g57_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_8 all_nil (by decide +kernel)

def g57_9 : List (ℕ × List ℕ) := decodeGroup [0xc02018050dc07010330, 0xc02018050dc07010340, 0xc02018050dc07010350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57_9 : ∀ m ∈ g57_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g57_9 all_nil (by decide +kernel)

def g57 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014372]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d57 : ∀ m ∈ g57, Dead 8 m.1 m.2 :=
  dead_group (g57_1 ++ (g57_2 ++ (g57_3 ++ (g57_4 ++ (g57_5 ++ (g57_6 ++ (g57_7 ++ (g57_8 ++ g57_9)))))))) 6 8 g57 (all_append d57_1 (all_append d57_2 (all_append d57_3 (all_append d57_4 (all_append d57_5 (all_append d57_6 (all_append d57_7 (all_append d57_8 d57_9)))))))) (by decide +kernel)

def g58_1 : List (ℕ × List ℕ) := decodeGroup [0x701003008060e03a1, 0x701003008060143a1, 0x1c0400c02018050e03a0, 0x70100300806014431, 0x1c0400c02018050e0430, 0x701003008050e0391, 0x70100300805018391, 0x1c0400c02014060e0390, 0x70100300805018431, 0x1c0400c02014060e0430, 0x7010030180500a661, 0x1c0400c06014020e2660]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_1 : ∀ m ∈ g58_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_1 all_nil (by decide +kernel)

def g58_2 : List (ℕ × List ℕ) := decodeGroup [0x70100301805008cd1, 0x1c0400c06014020e0cd0, 0x7010030180500a671, 0x1c0400c06014020e2670, 0x70100301805008da1, 0x1c0400c06014020e0da0, 0x1c0400806016682, 0x701002018050e2681, 0x7010020180500e681, 0x1c0400806014030e2680, 0x7010020180500d7d1, 0x1c0400806014030e17d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_2 : ∀ m ∈ g58_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_2 all_nil (by decide +kernel)

def g58_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0400806016692, 0x701002018050e2691, 0x7010020180500e691, 0x1c0400806014030e2690, 0x7010020180500d8a1, 0x1c0400806014030e18a0, 0x1c03008060166a2, 0x700c02018050e26a1, 0x700c02018050126a1, 0x1c0300806014040e26a0, 0x700c0201805011f51, 0x1c0300806014040e1f50]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_3 : ∀ m ∈ g58_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_3 all_nil (by decide +kernel)

def g58_4 : List (ℕ × List ℕ) := decodeGroup [0x1c03008060166b2, 0x700c02018050e26b1, 0x700c02018050126b1, 0x1c0300806014040e26b0, 0x700c0201805012021, 0x1c0300806014040e2020, 0x1003008060166c2, 0x400c02018050e26c1, 0x400c020180501e6c1, 0x100300806014070e26c0, 0x400c020180501e6d1, 0x100300806014070e26d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_4 : ∀ m ∈ g58_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_4 all_nil (by decide +kernel)

def g58_5 : List (ℕ × List ℕ) := decodeGroup [0x1003008060166e2, 0x400c02018050e26e1, 0x400c020180501e6e1, 0x100300806014070e26e0, 0x400c020180501e6f1, 0x100300806014070e26f0, 0x1c0400c020e006014380, 0x1c04008060e003014200, 0x1c03008060e0040142c0, 0x1003008060e0070143c0, 0x1c03008050e004018300, 0x700c06014380080c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_5 : ∀ m ∈ g58_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_5 all_nil (by decide +kernel)

def g58_6 : List (ℕ × List ℕ) := decodeGroup [0x1c03018050e0040080c0, 0x700c06014380080e1, 0x1c03018050e0040080e0, 0x1c02018050e00400c1c0, 0xc02018050e007010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58_6 : ∀ m ∈ g58_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g58_6 all_nil (by decide +kernel)

def g58 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014382]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d58 : ∀ m ∈ g58, Dead 8 m.1 m.2 :=
  dead_group (g58_1 ++ (g58_2 ++ (g58_3 ++ (g58_4 ++ (g58_5 ++ g58_6))))) 6 8 g58 (all_append d58_1 (all_append d58_2 (all_append d58_3 (all_append d58_4 (all_append d58_5 d58_6))))) (by decide +kernel)

def g59_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014431, 0x1c0400c02018050e4430, 0x701003008060e4371, 0x70100300806014371, 0x1c0400c02018050e4370, 0x70100300805018431, 0x1c0400c02014060e4430, 0x701003008050e4381, 0x70100300805018381, 0x1c0400c02014060e4380, 0x70100301805008c21, 0x1c0400c06014020e4c20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_1 : ∀ m ∈ g59_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_1 all_nil (by decide +kernel)

def g59_2 : List (ℕ × List ℕ) := decodeGroup [0x7010030180500a701, 0x1c0400c06014020e6700, 0x70100301805008e61, 0x1c0400c06014020e4e60, 0x7010030180500a711, 0x1c0400c06014020e6710, 0x1c0400806015722, 0x701002018050e5721, 0x7010020180500d721, 0x1c0400806014030e5720, 0x7010020180500e721, 0x1c0400806014030e6720]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_2 : ∀ m ∈ g59_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_2 all_nil (by decide +kernel)

def g59_3 : List (ℕ × List ℕ) := decodeGroup [0x1c0400806015962, 0x701002018050e5961, 0x7010020180500d961, 0x1c0400806014030e5960, 0x7010020180500e731, 0x1c0400806014030e6730, 0x700c0201805011ea1, 0x1c0300806014040e5ea0, 0x700c0201805012741, 0x1c0300806014040e6740, 0x700c02018050120e1, 0x1c0300806014040e60e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_3 : ∀ m ∈ g59_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_3 all_nil (by decide +kernel)

def g59_4 : List (ℕ × List ℕ) := decodeGroup [0x700c0201805012751, 0x1c0300806014040e6750, 0x400c020180501e761, 0x100300806014070e6760, 0x400c020180501e771, 0x100300806014070e6770, 0x400c020180501e781, 0x100300806014070e6780, 0x400c020180501e791, 0x100300806014070e6790, 0x70100300839014381, 0x1c0400c020e406014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_4 : ∀ m ∈ g59_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_4 all_nil (by decide +kernel)

def g59_5 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c020e406014390, 0x1c0400c060e402014100, 0x1c0400c060e402014120, 0x1c04008060e403014200, 0x1c03008060e4040142b0, 0x1c03008060e4040142c0, 0x1003008060e4070143c0, 0x1c03008050e404018300, 0x700c0201439010311, 0x1c03008050e404018310, 0x700c06014390080c1, 0x1c03018050e4040080c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_5 : ∀ m ∈ g59_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_5 all_nil (by decide +kernel)

def g59_6 : List (ℕ × List ℕ) := decodeGroup [0x700c06014390080e1, 0x1c03018050e4040080e0, 0x1c02018050e40400c1c0, 0xc02018050e407010340]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59_6 : ∀ m ∈ g59_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g59_6 all_nil (by decide +kernel)

def g59 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014392]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d59 : ∀ m ∈ g59, Dead 8 m.1 m.2 :=
  dead_group (g59_1 ++ (g59_2 ++ (g59_3 ++ (g59_4 ++ (g59_5 ++ g59_6))))) 6 8 g59 (all_append d59_1 (all_append d59_2 (all_append d59_3 (all_append d59_4 (all_append d59_5 d59_6))))) (by decide +kernel)

def g60_1 : List (ℕ × List ℕ) := decodeGroup [0x70100300806014431, 0x1c0400c02018050e8430, 0x701003008060e8381, 0x70100300806014381, 0x1c0400c02018050e8380, 0x70100300805018431, 0x1c0400c02014060e8430, 0x701003008050e8371, 0x70100300805018371, 0x1c0400c02014060e8370, 0x70100301805008d81, 0x1c0400c06014020e8d80]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_1 : ∀ m ∈ g60_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_1 all_nil (by decide +kernel)

def g60_2 : List (ℕ × List ℕ) := decodeGroup [0x7010030180500a7a1, 0x1c0400c06014020ea7a0, 0x70100301805008cf1, 0x1c0400c06014020e8cf0, 0x7010030180500a7b1, 0x1c0400c06014020ea7b0, 0x7010020180500d881, 0x1c0400806014030e9880, 0x1c04008060167c2, 0x701002018050ea7c1, 0x7010020180500e7c1, 0x1c0400806014030ea7c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_2 : ∀ m ∈ g60_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_2 all_nil (by decide +kernel)

def g60_3 : List (ℕ × List ℕ) := decodeGroup [0x7010020180500d7f1, 0x1c0400806014030e97f0, 0x1c04008060167d2, 0x701002018050ea7d1, 0x7010020180500e7d1, 0x1c0400806014030ea7d0, 0x700c0201805012001, 0x1c0300806014040ea000, 0x700c02018050127e1, 0x1c0300806014040ea7e0, 0x700c0201805011f71, 0x1c0300806014040e9f70]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_3 : ∀ m ∈ g60_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_3 all_nil (by decide +kernel)

def g60_4 : List (ℕ × List ℕ) := decodeGroup [0x700c02018050127f1, 0x1c0300806014040ea7f0, 0x400c020180501e801, 0x100300806014070ea800, 0x100300806016812, 0x400c02018050ea811, 0x400c020180501e811, 0x100300806014070ea810, 0x400c020180501e821, 0x100300806014070ea820, 0x100300806016832, 0x400c02018050ea831]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_4 : ∀ m ∈ g60_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_4 all_nil (by decide +kernel)

def g60_5 : List (ℕ × List ℕ) := decodeGroup [0x400c020180501e831, 0x100300806014070ea830, 0x7010030083a014371, 0x1c0400c020e806014370, 0x7010030083a018381, 0x1c0400c020e806014380, 0x1c0400c020e8392, 0x7010030083a014391, 0x7010030083a018391, 0x1c0400c020e806014390, 0x1c0400c020e8060143a0, 0x1c0400c060e8020140f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_5 : ∀ m ∈ g60_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_5 all_nil (by decide +kernel)

def g60_6 : List (ℕ × List ℕ) := decodeGroup [0x1c0400c060e802014100, 0x1c0400c060e802014120, 0x7010020183a0141f1, 0x1c04008060e8030141f0, 0x1c04008060e803014200, 0x7010020183a014221, 0x1c04008060e803014220, 0x1c04008060e803014210, 0x1c03008060e8040142b0, 0x1c03008060e8040142c0, 0x1c03008060e8040142e0, 0x1c03008060e8040142d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_6 : ∀ m ∈ g60_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_6 all_nil (by decide +kernel)

def g60_7 : List (ℕ × List ℕ) := decodeGroup [0x400c020183a0143b1, 0x1003008060e8070143b0, 0x1003008060e8070143c0, 0x400c020183a0143d1, 0x1003008060e8070143d0, 0x1003008060e8070143e0, 0x1c0400c050e802018130, 0x1c0400c050e802018140, 0x1c0400c050e802018160, 0x7010020143a018241, 0x1c04008050e803018240, 0x1c04008050e803018260]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_7 : ∀ m ∈ g60_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_7 all_nil (by decide +kernel)

def g60_8 : List (ℕ × List ℕ) := decodeGroup [0x7010020143a018251, 0x1c04008050e803018250, 0x1c03008050e8040182f0, 0x1c03008050e804018300, 0x1c03008050e804018320, 0x1c03008050e804018310, 0x1003008050e8070183f0, 0x1003008050e807018400, 0x1003008050e807018420, 0x1c04018050e803008080, 0x1c04018050e803008090, 0x1c04018050e8030080a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_8 : ∀ m ∈ g60_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_8 all_nil (by decide +kernel)

def g60_9 : List (ℕ × List ℕ) := decodeGroup [0x700c060143a0080c1, 0x1c03018050e8040080c0, 0x1c03018050e8040080d0, 0x700c060143a0080e1, 0x1c03018050e8040080e0, 0x1003018050e807008170, 0x1003018050e807008180, 0x1003018050e8070081a0, 0x1c02018050e80400c1b0, 0x1c02018050e80400c1c0, 0x1c02018050e80400c1e0, 0x4008060143a01c271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_9 : ∀ m ∈ g60_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_9 all_nil (by decide +kernel)

def g60_10 : List (ℕ × List ℕ) := decodeGroup [0x1002018050e80700c270, 0x1002018050e80700c280, 0x1002018050e80700c290, 0x4008060143a01c2a1, 0x1002018050e80700c2a0, 0xc02018050e807010330, 0xc02018050e807010340, 0xc02018050e807010350, 0xc02018050e807010360]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60_10 : ∀ m ∈ g60_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g60_10 all_nil (by decide +kernel)

def g60 : List (ℕ × List ℕ) := decodeGroup [0x701003008060143a2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d60 : ∀ m ∈ g60, Dead 8 m.1 m.2 :=
  dead_group (g60_1 ++ (g60_2 ++ (g60_3 ++ (g60_4 ++ (g60_5 ++ (g60_6 ++ (g60_7 ++ (g60_8 ++ (g60_9 ++ g60_10))))))))) 6 8 g60 (all_append d60_1 (all_append d60_2 (all_append d60_3 (all_append d60_4 (all_append d60_5 (all_append d60_6 (all_append d60_7 (all_append d60_8 (all_append d60_9 d60_10))))))))) (by decide +kernel)

def g61_1 : List (ℕ × List ℕ) := decodeGroup [0x601003008050ec431, 0x180400c020ec3d2, 0x180400c020143d2, 0x601003008050ec3d1, 0x601003014020ecc41, 0x601003014020ee841, 0x601003014020ece81, 0x601003014020ee851, 0x1804008050ed742, 0x601002014030ed741, 0x601002014030ee861, 0x1804008050ed982]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d61_1 : ∀ m ∈ g61_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g61_1 all_nil (by decide +kernel)

def g61_2 : List (ℕ × List ℕ) := decodeGroup [0x601002014030ed981, 0x601002014030ee871, 0x600c02014040edec1, 0x600c02014040ee881, 0x600c02014040ee101, 0x600c02014040ee891, 0x400c02014060ee621, 0x400c02014060ee8a1, 0x400c02014060ee761, 0x400c02014060ee8b1, 0x180400c3b008102, 0x6010030ec02014101]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d61_2 : ∀ m ∈ g61_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g61_2 all_nil (by decide +kernel)

def g61_3 : List (ℕ × List ℕ) := decodeGroup [0x180400c3b008122, 0x6010030ec02014121, 0x6010020ec03014201, 0x600c020ec040142b1, 0x18030083b0102c2, 0x600c020ec040142c1, 0x400c020ec06014381, 0x400c020ec06014391, 0x18030143b0080c2, 0x600c050ec040080c1, 0x18030143b0080e2, 0x600c050ec040080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d61_3 : ∀ m ∈ g61_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g61_3 all_nil (by decide +kernel)

def g61_4 : List (ℕ × List ℕ) := decodeGroup [0x6008050ec0400c1c1, 0x10020143b018242, 0x4008050ec0600c241, 0x3008050ec06010301, 0x3008050ec06010311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d61_4 : ∀ m ∈ g61_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g61_4 all_nil (by decide +kernel)

def g61 : List (ℕ × List ℕ) := decodeGroup [0x180400c020143b3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d61 : ∀ m ∈ g61, Dead 8 m.1 m.2 :=
  dead_group (g61_1 ++ (g61_2 ++ (g61_3 ++ g61_4))) 6 8 g61 (all_append d61_1 (all_append d61_2 (all_append d61_3 d61_4))) (by decide +kernel)

def g62_1 : List (ℕ × List ℕ) := decodeGroup [0x60100300807014431, 0x180400c0201c050ec430, 0x601003008070ec3d1, 0x601003008070143d1, 0x180400c0201c050ec3d0, 0x601003008050ec431, 0x6010030080501c431, 0x180400c02014070ec430, 0x601003008050ec3e1, 0x6010030080501c3e1, 0x180400c02014070ec3e0, 0x60100301c05008c41]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62_1 : ∀ m ∈ g62_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g62_1 all_nil (by decide +kernel)

def g62_2 : List (ℕ × List ℕ) := decodeGroup [0x180400c07014020ecc40, 0x60100301c0500a841, 0x180400c07014020ee840, 0x60100301c05008e81, 0x180400c07014020ece80, 0x60100301c0500a851, 0x180400c07014020ee850, 0x180400807015742, 0x60100201c050ed741, 0x60100201c0500d741, 0x180400807014030ed740, 0x60100201c0500e861]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62_2 : ∀ m ∈ g62_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g62_2 all_nil (by decide +kernel)

def g62_3 : List (ℕ × List ℕ) := decodeGroup [0x180400807014030ee860, 0x180400807015982, 0x60100201c050ed981, 0x60100201c0500d981, 0x180400807014030ed980, 0x60100201c0500e871, 0x180400807014030ee870, 0x600c0201c05011ec1, 0x180300807014040edec0, 0x600c0201c05012881, 0x180300807014040ee880, 0x600c0201c05012101]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62_3 : ∀ m ∈ g62_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g62_3 all_nil (by decide +kernel)

def g62_4 : List (ℕ × List ℕ) := decodeGroup [0x180300807014040ee100, 0x600c0201c05012891, 0x180300807014040ee890, 0x400c0201c0501a621, 0x100300807014060ee620, 0x400c0201c0501a8a1, 0x100300807014060ee8a0, 0x400c0201c0501a761, 0x100300807014060ee760, 0x400c0201c0501a8b1, 0x100300807014060ee8b0, 0x6010030083b0143b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62_4 : ∀ m ∈ g62_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g62_4 all_nil (by decide +kernel)

def g62_5 : List (ℕ × List ℕ) := decodeGroup [0x180400c020ec070143b0, 0x180400c020ec3c2, 0x6010030083b0143c1, 0x6010030083b01c3c1, 0x180400c020ec070143c0, 0x60100301c3b008101, 0x180400c070ec02014100, 0x60100301c3b008121, 0x180400c070ec02014120, 0x1804008070ec03014200, 0x1803008070ec040142b0, 0x600c0201c3b0102c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62_5 : ∀ m ∈ g62_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g62_5 all_nil (by decide +kernel)

def g62_6 : List (ℕ × List ℕ) := decodeGroup [0x1803008070ec040142c0, 0x1003008070ec06014380, 0x1003008070ec06014390, 0x6010030143b008181, 0x180400c050ec0201c180, 0x6010030143b0081a1, 0x180400c050ec0201c1a0, 0x6010020143b00c281, 0x1804008050ec0301c280, 0x600c020143b010331, 0x1803008050ec0401c330, 0x600c020143b010341]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62_6 : ∀ m ∈ g62_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g62_6 all_nil (by decide +kernel)

def g62_7 : List (ℕ × List ℕ) := decodeGroup [0x1803008050ec0401c340, 0x400c020143b018401, 0x1003008050ec0601c400, 0x600c070143b0080c1, 0x180301c050ec040080c0, 0x600c070143b0080e1, 0x180301c050ec040080e0, 0x180201c050ec0400c1c0, 0x4008070143b018241, 0x100201c050ec0600c240, 0xc0201c050ec06010300, 0xc0201c050ec06010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62_7 : ∀ m ∈ g62_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g62_7 all_nil (by decide +kernel)

def g62 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d62 : ∀ m ∈ g62, Dead 8 m.1 m.2 :=
  dead_group (g62_1 ++ (g62_2 ++ (g62_3 ++ (g62_4 ++ (g62_5 ++ (g62_6 ++ g62_7)))))) 6 8 g62 (all_append d62_1 (all_append d62_2 (all_append d62_3 (all_append d62_4 (all_append d62_5 (all_append d62_6 d62_7)))))) (by decide +kernel)

def g63_1 : List (ℕ × List ℕ) := decodeGroup [0x601003008070f03e1, 0x601003008070143e1, 0x180400c0201c050f03e0, 0x60100300807014431, 0x180400c0201c050f0430, 0x180400c020143d2, 0x601003008050f03d1, 0x6010030080501c3d1, 0x180400c02014070f03d0, 0x6010030080501c431, 0x180400c02014070f0430, 0x60100301c0500a8c1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d63_1 : ∀ m ∈ g63_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g63_1 all_nil (by decide +kernel)

def g63_2 : List (ℕ × List ℕ) := decodeGroup [0x180400c07014020f28c0, 0x60100301c05008d11, 0x180400c07014020f0d10, 0x60100301c0500a8d1, 0x180400c07014020f28d0, 0x60100301c05008de1, 0x180400c07014020f0de0, 0x1804008070168e2, 0x60100201c050f28e1, 0x60100201c0500e8e1, 0x180400807014030f28e0, 0x60100201c0500d811]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d63_2 : ∀ m ∈ g63_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g63_2 all_nil (by decide +kernel)

def g63_3 : List (ℕ × List ℕ) := decodeGroup [0x180400807014030f1810, 0x1804008070168f2, 0x60100201c050f28f1, 0x60100201c0500e8f1, 0x180400807014030f28f0, 0x60100201c0500d8e1, 0x180400807014030f18e0, 0x600c0201c05012901, 0x180300807014040f2900, 0x600c0201c05011f91, 0x180300807014040f1f90, 0x600c0201c05012911]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d63_3 : ∀ m ∈ g63_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g63_3 all_nil (by decide +kernel)

def g63_4 : List (ℕ × List ℕ) := decodeGroup [0x180300807014040f2910, 0x600c0201c05012061, 0x180300807014040f2060, 0x400c0201c0501a921, 0x100300807014060f2920, 0x400c0201c0501a6d1, 0x100300807014060f26d0, 0x400c0201c0501a931, 0x100300807014060f2930, 0x400c0201c0501a821, 0x100300807014060f2820, 0x180400c020f0070143c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d63_4 : ∀ m ∈ g63_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g63_4 all_nil (by decide +kernel)

def g63_5 : List (ℕ × List ℕ) := decodeGroup [0x1804008070f003014200, 0x1803008070f0040142c0, 0x1803008050f00401c340, 0x600c070143c0080c1, 0x180301c050f0040080c0, 0x600c070143c0080e1, 0x180301c050f0040080e0, 0x180201c050f00400c1c0, 0xc0201c050f006010300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d63_5 : ∀ m ∈ g63_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g63_5 all_nil (by decide +kernel)

def g63 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d63 : ∀ m ∈ g63, Dead 8 m.1 m.2 :=
  dead_group (g63_1 ++ (g63_2 ++ (g63_3 ++ (g63_4 ++ g63_5)))) 6 8 g63 (all_append d63_1 (all_append d63_2 (all_append d63_3 (all_append d63_4 d63_5)))) (by decide +kernel)

def g64_1 : List (ℕ × List ℕ) := decodeGroup [0x601003008050f4431, 0x180400c020f43b2, 0x180400c020143b2, 0x601003008050f43b1, 0x601003014020f4c61, 0x601003014020f6941, 0x601003014020f4ea1, 0x601003014020f6951, 0x601002014030f5761, 0x1804008050f6962, 0x601002014030f6961, 0x601002014030f59a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d64_1 : ∀ m ∈ g64_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g64_1 all_nil (by decide +kernel)

def g64_2 : List (ℕ × List ℕ) := decodeGroup [0x1804008050f6972, 0x601002014030f6971, 0x600c02014040f5ee1, 0x600c02014040f6981, 0x600c02014040f6121, 0x600c02014040f6991, 0x400c02014060f6641, 0x400c02014060f69a1, 0x400c02014060f6781, 0x400c02014060f69b1, 0x6010030f402014101, 0x6010030f402014121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d64_2 : ∀ m ∈ g64_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g64_2 all_nil (by decide +kernel)

def g64_3 : List (ℕ × List ℕ) := decodeGroup [0x18040083d0141f2, 0x6010020f4030141f1, 0x6010020f403014201, 0x18040083d014222, 0x6010020f403014221, 0x600c020f4040142b1, 0x600c020f4040142c1, 0x400c020f406014381, 0x400c020f406014391, 0x6010050f403008081, 0x6010050f4030080a1, 0x18030143d0080c2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d64_3 : ∀ m ∈ g64_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g64_3 all_nil (by decide +kernel)

def g64_4 : List (ℕ × List ℕ) := decodeGroup [0x600c050f4040080c1, 0x18030143d0080e2, 0x600c050f4040080e1, 0x6008050f40400c1b1, 0x6008050f40400c1c1, 0x6008050f40400c1e1, 0x10020143d018242, 0x4008050f40600c241, 0x10020143d018252, 0x4008050f40600c251, 0x3008050f406010301, 0x3008050f406010311]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d64_4 : ∀ m ∈ g64_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g64_4 all_nil (by decide +kernel)

def g64 : List (ℕ × List ℕ) := decodeGroup [0x180400c020143d3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d64 : ∀ m ∈ g64, Dead 8 m.1 m.2 :=
  dead_group (g64_1 ++ (g64_2 ++ (g64_3 ++ g64_4))) 6 8 g64 (all_append d64_1 (all_append d64_2 (all_append d64_3 d64_4))) (by decide +kernel)

def g65_1 : List (ℕ × List ℕ) := decodeGroup [0x60100300807014431, 0x180400c0201c050f4430, 0x601003008070f43b1, 0x601003008070143b1, 0x180400c0201c050f43b0, 0x601003008050f4431, 0x6010030080501c431, 0x180400c02014070f4430, 0x601003008050f43c1, 0x6010030080501c3c1, 0x180400c02014070f43c0, 0x60100301c05008c61]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_1 : ∀ m ∈ g65_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_1 all_nil (by decide +kernel)

def g65_2 : List (ℕ × List ℕ) := decodeGroup [0x180400c07014020f4c60, 0x60100301c0500a941, 0x180400c07014020f6940, 0x60100301c05008ea1, 0x180400c07014020f4ea0, 0x60100301c0500a951, 0x180400c07014020f6950, 0x60100201c0500d761, 0x180400807014030f5760, 0x180400807016962, 0x60100201c050f6961, 0x60100201c0500e961]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_2 : ∀ m ∈ g65_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_2 all_nil (by decide +kernel)

def g65_3 : List (ℕ × List ℕ) := decodeGroup [0x180400807014030f6960, 0x60100201c0500d9a1, 0x180400807014030f59a0, 0x180400807016972, 0x60100201c050f6971, 0x60100201c0500e971, 0x180400807014030f6970, 0x600c0201c05011ee1, 0x180300807014040f5ee0, 0x600c0201c05012981, 0x180300807014040f6980, 0x600c0201c05012121]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_3 : ∀ m ∈ g65_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_3 all_nil (by decide +kernel)

def g65_4 : List (ℕ × List ℕ) := decodeGroup [0x180300807014040f6120, 0x600c0201c05012991, 0x180300807014040f6990, 0x400c0201c0501a641, 0x100300807014060f6640, 0x400c0201c0501a9a1, 0x100300807014060f69a0, 0x400c0201c0501a781, 0x100300807014060f6780, 0x400c0201c0501a9b1, 0x100300807014060f69b0, 0x180400c020f43b2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_4 : ∀ m ∈ g65_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_4 all_nil (by decide +kernel)

def g65_5 : List (ℕ × List ℕ) := decodeGroup [0x6010030083d0143b1, 0x6010030083d01c3b1, 0x180400c020f4070143b0, 0x6010030083d0143c1, 0x180400c020f4070143c0, 0x6010030083d0143d1, 0x180400c020f4070143d0, 0x180400c070f402014100, 0x180400c070f402014120, 0x60100201c3d0141f1, 0x1804008070f4030141f0, 0x1804008070f403014200]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_5 : ∀ m ∈ g65_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_5 all_nil (by decide +kernel)

def g65_6 : List (ℕ × List ℕ) := decodeGroup [0x60100201c3d014221, 0x1804008070f403014220, 0x1803008070f4040142b0, 0x1803008070f4040142c0, 0x1003008070f406014380, 0x1003008070f406014390, 0x6010030143d008181, 0x180400c050f40201c180, 0x6010030143d0081a1, 0x180400c050f40201c1a0, 0x1804008050f4272, 0x6010020143d01c271]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_6 : ∀ m ∈ g65_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_6 all_nil (by decide +kernel)

def g65_7 : List (ℕ × List ℕ) := decodeGroup [0x6010020143d00c271, 0x1804008050f40301c270, 0x6010020143d00c281, 0x1804008050f40301c280, 0x600c020143d010331, 0x1803008050f40401c330, 0x600c020143d010341, 0x1803008050f40401c340, 0x600c020143d010351, 0x1803008050f40401c350, 0x400c020143d018401, 0x1003008050f40601c400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_7 : ∀ m ∈ g65_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_7 all_nil (by decide +kernel)

def g65_8 : List (ℕ × List ℕ) := decodeGroup [0x400c020143d018421, 0x1003008050f40601c420, 0x180401c050f403008080, 0x180401c050f4030080a0, 0x600c070143d0080c1, 0x180301c050f4040080c0, 0x600c070143d0080e1, 0x180301c050f4040080e0, 0x180201c050f40400c1b0, 0x180201c050f40400c1c0, 0x180201c050f40400c1e0, 0x4008070143d018241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_8 : ∀ m ∈ g65_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_8 all_nil (by decide +kernel)

def g65_9 : List (ℕ × List ℕ) := decodeGroup [0x100201c050f40600c240, 0x4008070143d018251, 0x100201c050f40600c250, 0xc0201c050f406010300, 0xc0201c050f406010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65_9 : ∀ m ∈ g65_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g65_9 all_nil (by decide +kernel)

def g65 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143d2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d65 : ∀ m ∈ g65, Dead 8 m.1 m.2 :=
  dead_group (g65_1 ++ (g65_2 ++ (g65_3 ++ (g65_4 ++ (g65_5 ++ (g65_6 ++ (g65_7 ++ (g65_8 ++ g65_9)))))))) 6 8 g65 (all_append d65_1 (all_append d65_2 (all_append d65_3 (all_append d65_4 (all_append d65_5 (all_append d65_6 (all_append d65_7 (all_append d65_8 d65_9)))))))) (by decide +kernel)

def g66_1 : List (ℕ × List ℕ) := decodeGroup [0x60100300807014431, 0x180400c0201c050f8430, 0x601003008070f83c1, 0x601003008070143c1, 0x180400c0201c050f83c0, 0x6010030080501c431, 0x180400c02014070f8430, 0x180400c020143b2, 0x601003008050f83b1, 0x6010030080501c3b1, 0x180400c02014070f83b0, 0x60100301c05008dc1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_1 : ∀ m ∈ g66_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_1 all_nil (by decide +kernel)

def g66_2 : List (ℕ × List ℕ) := decodeGroup [0x180400c07014020f8dc0, 0x60100301c0500a9c1, 0x180400c07014020fa9c0, 0x60100301c05008d31, 0x180400c07014020f8d30, 0x60100301c0500a9d1, 0x180400c07014020fa9d0, 0x60100201c0500d8c1, 0x180400807014030f98c0, 0x1804008070169e2, 0x60100201c050fa9e1, 0x60100201c0500e9e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_2 : ∀ m ∈ g66_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_2 all_nil (by decide +kernel)

def g66_3 : List (ℕ × List ℕ) := decodeGroup [0x180400807014030fa9e0, 0x60100201c0500d831, 0x180400807014030f9830, 0x1804008070169f2, 0x60100201c050fa9f1, 0x60100201c0500e9f1, 0x180400807014030fa9f0, 0x600c0201c05012041, 0x180300807014040fa040, 0x600c0201c05012a01, 0x180300807014040faa00, 0x600c0201c05011fb1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_3 : ∀ m ∈ g66_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_3 all_nil (by decide +kernel)

def g66_4 : List (ℕ × List ℕ) := decodeGroup [0x180300807014040f9fb0, 0x600c0201c05012a11, 0x180300807014040faa10, 0x400c0201c0501a801, 0x100300807014060fa800, 0x400c0201c0501aa21, 0x100300807014060faa20, 0x400c0201c0501a6f1, 0x100300807014060fa6f0, 0x400c0201c0501aa31, 0x100300807014060faa30, 0x6010030083e0143b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_4 : ∀ m ∈ g66_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_4 all_nil (by decide +kernel)

def g66_5 : List (ℕ × List ℕ) := decodeGroup [0x180400c020f8070143b0, 0x6010030083e01c3c1, 0x180400c020f8070143c0, 0x180400c020f83d2, 0x6010030083e0143d1, 0x6010030083e01c3d1, 0x180400c020f8070143d0, 0x180400c020f8070143e0, 0x60100301c3e008101, 0x180400c070f802014100, 0x60100301c3e008121, 0x180400c070f802014120]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_5 : ∀ m ∈ g66_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_5 all_nil (by decide +kernel)

def g66_6 : List (ℕ × List ℕ) := decodeGroup [0x60100201c3e0141f1, 0x1804008070f8030141f0, 0x1804008070f803014200, 0x60100201c3e014221, 0x1804008070f803014220, 0x1804008070f803014210, 0x1803008070f8040142b0, 0x600c0201c3e0102c1, 0x1803008070f8040142c0, 0x1803008070f8040142d0, 0x1003008070f806014370, 0x1003008070f806014380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_6 : ∀ m ∈ g66_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_6 all_nil (by decide +kernel)

def g66_7 : List (ℕ × List ℕ) := decodeGroup [0x1003008070f806014390, 0x180400c050f80201c180, 0x180400c050f80201c1a0, 0x6010020143e01c271, 0x1804008050f80301c270, 0x1804008050f80301c280, 0x6010020143e01c2a1, 0x1804008050f80301c2a0, 0x1803008050f80401c330, 0x1803008050f80401c340, 0x1803008050f80401c350, 0x1003008050f80601c3f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_7 : ∀ m ∈ g66_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_7 all_nil (by decide +kernel)

def g66_8 : List (ℕ × List ℕ) := decodeGroup [0x1003008050f80601c400, 0x1003008050f80601c420, 0x180401c050f803008080, 0x180401c050f8030080a0, 0x600c070143e0080c1, 0x180301c050f8040080c0, 0x600c070143e0080e1, 0x180301c050f8040080e0, 0x100301c050f806008140, 0x100301c050f806008160, 0x180201c050f80400c1b0, 0x180201c050f80400c1c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_8 : ∀ m ∈ g66_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_8 all_nil (by decide +kernel)

def g66_9 : List (ℕ × List ℕ) := decodeGroup [0x180201c050f80400c1e0, 0x4008070143e018241, 0x100201c050f80600c240, 0x4008070143e018251, 0x100201c050f80600c250, 0x100201c050f80600c260, 0xc0201c050f8060102f0, 0xc0201c050f806010300, 0xc0201c050f806010310]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66_9 : ∀ m ∈ g66_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g66_9 all_nil (by decide +kernel)

def g66 : List (ℕ × List ℕ) := decodeGroup [0x601003008070143e2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d66 : ∀ m ∈ g66, Dead 8 m.1 m.2 :=
  dead_group (g66_1 ++ (g66_2 ++ (g66_3 ++ (g66_4 ++ (g66_5 ++ (g66_6 ++ (g66_7 ++ (g66_8 ++ g66_9)))))))) 6 8 g66 (all_append d66_1 (all_append d66_2 (all_append d66_3 (all_append d66_4 (all_append d66_5 (all_append d66_6 (all_append d66_7 (all_append d66_8 d66_9)))))))) (by decide +kernel)

def g67_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018431, 0x140400c0201c060fc430, 0x501003008070fc411, 0x50100300807018411, 0x140400c0201c060fc410, 0x5010030080601c431, 0x140400c02018070fc430, 0x501003008060fc421, 0x5010030080601c421, 0x140400c02018070fc420, 0x50100301c06008f21, 0x140400c07018020fcf20]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_1 : ∀ m ∈ g67_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_1 all_nil (by decide +kernel)

def g67_2 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600aa41, 0x140400c07018020fea40, 0x50100301c06009101, 0x140400c07018020fd100, 0x50100301c0600aa51, 0x140400c07018020fea50, 0x50100201c0600da21, 0x140400807018030fda20, 0x14040080701aa62, 0x50100201c060fea61, 0x50100201c0600ea61, 0x140400807018030fea60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_2 : ∀ m ∈ g67_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_2 all_nil (by decide +kernel)

def g67_3 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600dc01, 0x140400807018030fdc00, 0x14040080701aa72, 0x50100201c060fea71, 0x50100201c0600ea71, 0x140400807018030fea70, 0x500c0201c060121a1, 0x140300807018040fe1a0, 0x500c0201c06012a81, 0x140300807018040fea80, 0x500c0201c06012381, 0x140300807018040fe380]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_3 : ∀ m ∈ g67_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_3 all_nil (by decide +kernel)

def g67_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c06012a91, 0x140300807018040fea90, 0x400c0201c06016621, 0x100300807018050fe620, 0x400c0201c06016aa1, 0x100300807018050feaa0, 0x400c0201c06016801, 0x100300807018050fe800, 0x400c0201c06016ab1, 0x100300807018050feab0, 0x140400c020fc070183f0, 0x5010030083f018401]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_4 : ∀ m ∈ g67_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_4 all_nil (by decide +kernel)

def g67_5 : List (ℕ × List ℕ) := decodeGroup [0x5010030083f01c401, 0x140400c020fc07018400, 0x5010030083f018421, 0x140400c020fc07018420, 0x50100301c3f008141, 0x140400c070fc02018140, 0x50100201c3f018241, 0x1404008070fc03018240, 0x1404008070fc03018260, 0x50100201c3f018251, 0x1404008070fc03018250, 0x1403008070fc04018300]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_5 : ∀ m ∈ g67_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_5 all_nil (by decide +kernel)

def g67_6 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c3f010311, 0x1403008070fc04018310, 0x1003008070fc05018380, 0x1003008070fc05018390, 0x140400c060fc0201c180, 0x140400c060fc0201c1a0, 0x5010020183f01c271, 0x1404008060fc0301c270, 0x1404008060fc0301c280, 0x5010020183f01c2a1, 0x1404008060fc0301c2a0, 0x1403008060fc0401c330]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_6 : ∀ m ∈ g67_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_6 all_nil (by decide +kernel)

def g67_7 : List (ℕ × List ℕ) := decodeGroup [0x1403008060fc0401c340, 0x1403008060fc0401c350, 0x400c020183f0143b1, 0x1003008060fc0501c3b0, 0x1003008060fc0501c3c0, 0x400c020183f0143d1, 0x1003008060fc0501c3d0, 0x140401c060fc03008080, 0x140401c060fc030080a0, 0x500c070183f0080c1, 0x140301c060fc040080c0, 0x500c070183f0080e1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_7 : ∀ m ∈ g67_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_7 all_nil (by decide +kernel)

def g67_8 : List (ℕ × List ℕ) := decodeGroup [0x140301c060fc040080e0, 0x100301c060fc05008100, 0x100301c060fc05008120, 0x140201c060fc0400c1b0, 0x140201c060fc0400c1c0, 0x140201c060fc0400c1e0, 0x4008070183f0141f1, 0x100201c060fc0500c1f0, 0x100201c060fc0500c200, 0x4008070183f014221, 0x100201c060fc0500c220, 0xc0201c060fc050102b0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_8 : ∀ m ∈ g67_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_8 all_nil (by decide +kernel)

def g67_9 : List (ℕ × List ℕ) := decodeGroup [0xc0201c060fc050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67_9 : ∀ m ∈ g67_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g67_9 all_nil (by decide +kernel)

def g67 : List (ℕ × List ℕ) := decodeGroup [0x501003008070183f2]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d67 : ∀ m ∈ g67, Dead 8 m.1 m.2 :=
  dead_group (g67_1 ++ (g67_2 ++ (g67_3 ++ (g67_4 ++ (g67_5 ++ (g67_6 ++ (g67_7 ++ (g67_8 ++ g67_9)))))))) 6 8 g67 (all_append d67_1 (all_append d67_2 (all_append d67_3 (all_append d67_4 (all_append d67_5 (all_append d67_6 (all_append d67_7 (all_append d67_8 d67_9)))))))) (by decide +kernel)

def g68_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807100421, 0x50100300807018421, 0x140400c0201c06100420, 0x50100300807018431, 0x140400c0201c06100430, 0x50100300806100411, 0x5010030080601c411, 0x140400c0201807100410, 0x5010030080601c431, 0x140400c0201807100430, 0x50100301c0600aac1, 0x140400c0701802102ac0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d68_1 : ∀ m ∈ g68_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g68_1 all_nil (by decide +kernel)

def g68_2 : List (ℕ × List ℕ) := decodeGroup [0x50100301c06008fd1, 0x140400c0701802100fd0, 0x50100301c0600aad1, 0x140400c0701802102ad0, 0x50100301c06009081, 0x140400c0701802101080, 0x14040080701aae2, 0x50100201c06102ae1, 0x50100201c0600eae1, 0x14040080701803102ae0, 0x50100201c0600dad1, 0x14040080701803101ad0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d68_2 : ∀ m ∈ g68_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g68_2 all_nil (by decide +kernel)

def g68_3 : List (ℕ × List ℕ) := decodeGroup [0x14040080701aaf2, 0x50100201c06102af1, 0x50100201c0600eaf1, 0x14040080701803102af0, 0x50100201c0600db81, 0x14040080701803101b80, 0x500c0201c06012b01, 0x14030080701804102b00, 0x500c0201c06012251, 0x14030080701804102250, 0x500c0201c06012b11, 0x14030080701804102b10]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d68_3 : ∀ m ∈ g68_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g68_3 all_nil (by decide +kernel)

def g68_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c06012301, 0x14030080701804102300, 0x400c0201c06016b21, 0x10030080701805102b20, 0x400c0201c060166d1, 0x100300807018051026d0, 0x400c0201c06016b31, 0x10030080701805102b30, 0x400c0201c06016781, 0x10030080701805102780, 0x140400c0210007018400, 0x50100201c40018241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d68_4 : ∀ m ∈ g68_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g68_4 all_nil (by decide +kernel)

def g68_5 : List (ℕ × List ℕ) := decodeGroup [0x14040080710003018240, 0x14030080710004018300, 0x14030080710004018310, 0x10030080710005018380, 0x10030080710005018390, 0x1404008061000301c280, 0x1403008061000401c340, 0x1003008061000501c3c0, 0x500c07018400080c1, 0x140301c06100040080c0, 0x500c07018400080e1, 0x140301c06100040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d68_5 : ∀ m ∈ g68_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g68_5 all_nil (by decide +kernel)

def g68_6 : List (ℕ × List ℕ) := decodeGroup [0x100301c0610005008100, 0x100301c0610005008120, 0x140201c061000400c1c0, 0x100201c061000500c200, 0xc0201c06100050102b0, 0xc0201c06100050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d68_6 : ∀ m ∈ g68_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g68_6 all_nil (by decide +kernel)

def g68 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018402]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d68 : ∀ m ∈ g68, Dead 8 m.1 m.2 :=
  dead_group (g68_1 ++ (g68_2 ++ (g68_3 ++ (g68_4 ++ (g68_5 ++ g68_6))))) 6 8 g68 (all_append d68_1 (all_append d68_2 (all_append d68_3 (all_append d68_4 (all_append d68_5 d68_6))))) (by decide +kernel)

def g69_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018431, 0x140400c0201c06104430, 0x501003008071043f1, 0x501003008070183f1, 0x140400c0201c061043f0, 0x5010030080601c431, 0x140400c0201807104430, 0x50100300806104401, 0x5010030080601c401, 0x140400c0201807104400, 0x50100301c06008f41, 0x140400c0701802104f40]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_1 : ∀ m ∈ g69_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_1 all_nil (by decide +kernel)

def g69_2 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600ab41, 0x140400c0701802106b40, 0x50100301c06009121, 0x140400c0701802105120, 0x50100301c0600ab51, 0x140400c0701802106b50, 0x50100201c0600da41, 0x14040080701803105a40, 0x14040080701ab62, 0x50100201c06106b61, 0x50100201c0600eb61, 0x14040080701803106b60]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_2 : ∀ m ∈ g69_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_2 all_nil (by decide +kernel)

def g69_3 : List (ℕ × List ℕ) := decodeGroup [0x50100201c0600dc21, 0x14040080701803105c20, 0x14040080701ab72, 0x50100201c06106b71, 0x50100201c0600eb71, 0x14040080701803106b70, 0x500c0201c060121c1, 0x140300807018041061c0, 0x500c0201c06012b81, 0x14030080701804106b80, 0x500c0201c060123a1, 0x140300807018041063a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_3 : ∀ m ∈ g69_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_3 all_nil (by decide +kernel)

def g69_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c06012b91, 0x14030080701804106b90, 0x400c0201c06016641, 0x10030080701805106640, 0x400c0201c06016ba1, 0x10030080701805106ba0, 0x400c0201c06016821, 0x10030080701805106820, 0x400c0201c06016bb1, 0x10030080701805106bb0, 0x5010030084101c3f1, 0x140400c02104070183f0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_4 : ∀ m ∈ g69_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_4 all_nil (by decide +kernel)

def g69_5 : List (ℕ × List ℕ) := decodeGroup [0x50100300841018401, 0x140400c0210407018400, 0x140400c0210407018410, 0x140400c02104422, 0x50100300841018421, 0x5010030084101c421, 0x140400c0210407018420, 0x140400c0710402018130, 0x140400c0710402018140, 0x140400c0710402018160, 0x50100201c41018241, 0x14040080710403018240]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_5 : ∀ m ∈ g69_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_5 all_nil (by decide +kernel)

def g69_6 : List (ℕ × List ℕ) := decodeGroup [0x14040080710403018260, 0x50100201c41018251, 0x14040080710403018250, 0x140300807104040182f0, 0x14030080710404018300, 0x14030080710404018320, 0x14030080710404018310, 0x10030080710405018370, 0x10030080710405018380, 0x100300807104050183a0, 0x10030080710405018390, 0x140400c061040201c170]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_6 : ∀ m ∈ g69_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_6 all_nil (by decide +kernel)

def g69_7 : List (ℕ × List ℕ) := decodeGroup [0x140400c061040201c180, 0x140400c061040201c1a0, 0x5010020184101c271, 0x1404008061040301c270, 0x1404008061040301c280, 0x5010020184101c2a1, 0x1404008061040301c2a0, 0x1404008061040301c290, 0x1403008061040401c330, 0x1403008061040401c340, 0x1403008061040401c360, 0x1403008061040401c350]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_7 : ∀ m ∈ g69_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_7 all_nil (by decide +kernel)

def g69_8 : List (ℕ × List ℕ) := decodeGroup [0x400c02018410143b1, 0x1003008061040501c3b0, 0x1003008061040501c3c0, 0x1003008061040501c3e0, 0x400c02018410143d1, 0x1003008061040501c3d0, 0x140401c0610403008080, 0x140401c0610403008090, 0x140401c06104030080a0, 0x500c07018410080c1, 0x140301c06104040080c0, 0x140301c06104040080d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_8 : ∀ m ∈ g69_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_8 all_nil (by decide +kernel)

def g69_9 : List (ℕ × List ℕ) := decodeGroup [0x500c07018410080e1, 0x140301c06104040080e0, 0x100301c06104050080f0, 0x100301c0610405008100, 0x100301c0610405008120, 0x140201c061040400c1b0, 0x140201c061040400c1c0, 0x140201c061040400c1e0, 0x400807018410141f1, 0x100201c061040500c1f0, 0x100201c061040500c200, 0x100201c061040500c210]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_9 : ∀ m ∈ g69_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_9 all_nil (by decide +kernel)

def g69_10 : List (ℕ × List ℕ) := decodeGroup [0x40080701841014221, 0x100201c061040500c220, 0xc0201c06104050102b0, 0xc0201c06104050102c0, 0xc0201c06104050102d0, 0xc0201c06104050102e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69_10 : ∀ m ∈ g69_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g69_10 all_nil (by decide +kernel)

def g69 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018412]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d69 : ∀ m ∈ g69, Dead 8 m.1 m.2 :=
  dead_group (g69_1 ++ (g69_2 ++ (g69_3 ++ (g69_4 ++ (g69_5 ++ (g69_6 ++ (g69_7 ++ (g69_8 ++ (g69_9 ++ g69_10))))))))) 6 8 g69 (all_append d69_1 (all_append d69_2 (all_append d69_3 (all_append d69_4 (all_append d69_5 (all_append d69_6 (all_append d69_7 (all_append d69_8 (all_append d69_9 d69_10))))))))) (by decide +kernel)

def g70_1 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018431, 0x140400c0201c06108430, 0x50100300807108401, 0x50100300807018401, 0x140400c0201c06108400, 0x5010030080601c431, 0x140400c0201807108430, 0x501003008061083f1, 0x5010030080601c3f1, 0x140400c02018071083f0, 0x50100301c06009061, 0x140400c0701802109060]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d70_1 : ∀ m ∈ g70_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g70_1 all_nil (by decide +kernel)

def g70_2 : List (ℕ × List ℕ) := decodeGroup [0x50100301c0600abc1, 0x140400c070180210abc0, 0x50100301c06008ff1, 0x140400c0701802108ff0, 0x50100301c0600abd1, 0x140400c070180210abd0, 0x140400807019b62, 0x50100201c06109b61, 0x50100201c0600db61, 0x14040080701803109b60, 0x50100201c0600ebe1, 0x1404008070180310abe0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d70_2 : ∀ m ∈ g70_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g70_2 all_nil (by decide +kernel)

def g70_3 : List (ℕ × List ℕ) := decodeGroup [0x140400807019af2, 0x50100201c06109af1, 0x50100201c0600daf1, 0x14040080701803109af0, 0x50100201c0600ebf1, 0x1404008070180310abf0, 0x500c0201c060122e1, 0x1403008070180410a2e0, 0x500c0201c06012c01, 0x1403008070180410ac00, 0x500c0201c06012271, 0x1403008070180410a270]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d70_3 : ∀ m ∈ g70_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g70_3 all_nil (by decide +kernel)

def g70_4 : List (ℕ × List ℕ) := decodeGroup [0x500c0201c06012c11, 0x1403008070180410ac10, 0x400c0201c06016761, 0x1003008070180510a760, 0x400c0201c06016c21, 0x1003008070180510ac20, 0x400c0201c060166f1, 0x1003008070180510a6f0, 0x400c0201c06016c31, 0x1003008070180510ac30, 0x5010030084201c401, 0x140400c0210807018400]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d70_4 : ∀ m ∈ g70_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g70_4 all_nil (by decide +kernel)

def g70_5 : List (ℕ × List ℕ) := decodeGroup [0x140400c0210807018420, 0x50100201c42018241, 0x14040080710803018240, 0x50100201c42018251, 0x14040080710803018250, 0x14030080710804018300, 0x500c0201c42010311, 0x14030080710804018310, 0x10030080710805018380, 0x10030080710805018390, 0x140400c061080201c180, 0x140400c061080201c1a0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d70_5 : ∀ m ∈ g70_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g70_5 all_nil (by decide +kernel)

def g70_6 : List (ℕ × List ℕ) := decodeGroup [0x1404008061080301c280, 0x1403008061080401c330, 0x1403008061080401c340, 0x400c02018420143b1, 0x1003008061080501c3b0, 0x1003008061080501c3c0, 0x140401c0610803008080, 0x140401c06108030080a0, 0x500c07018420080c1, 0x140301c06108040080c0, 0x500c07018420080e1, 0x140301c06108040080e0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d70_6 : ∀ m ∈ g70_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g70_6 all_nil (by decide +kernel)

def g70_7 : List (ℕ × List ℕ) := decodeGroup [0x100301c0610805008100, 0x100301c0610805008120, 0x140201c061080400c1b0, 0x140201c061080400c1c0, 0x100201c061080500c200, 0xc0201c06108050102b0, 0xc0201c06108050102c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d70_7 : ∀ m ∈ g70_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g70_7 all_nil (by decide +kernel)

def g70 : List (ℕ × List ℕ) := decodeGroup [0x50100300807018422]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d70 : ∀ m ∈ g70, Dead 8 m.1 m.2 :=
  dead_group (g70_1 ++ (g70_2 ++ (g70_3 ++ (g70_4 ++ (g70_5 ++ (g70_6 ++ g70_7)))))) 6 8 g70 (all_append d70_1 (all_append d70_2 (all_append d70_3 (all_append d70_4 (all_append d70_5 (all_append d70_6 d70_7)))))) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rejectN : searchZ 9 rowsN = false :=
  search_of_run (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ (g11 ++ (g12 ++ (g13 ++ (g14 ++ (g15 ++ (g16 ++ (g17 ++ (g18 ++ (g19 ++ (g20 ++ (g21 ++ (g22 ++ (g23 ++ (g24 ++ (g25 ++ (g26 ++ (g27 ++ (g28 ++ (g29 ++ (g30 ++ (g31 ++ (g32 ++ (g33 ++ (g34 ++ (g35 ++ (g36 ++ (g37 ++ (g38 ++ (g39 ++ (g40 ++ (g41 ++ (g42 ++ (g43 ++ (g44 ++ (g45 ++ (g46 ++ (g47 ++ (g48 ++ (g49 ++ (g50 ++ (g51 ++ (g52 ++ (g53 ++ (g54 ++ (g55 ++ (g56 ++ (g57 ++ (g58 ++ (g59 ++ (g60 ++ (g61 ++ (g62 ++ (g63 ++ (g64 ++ (g65 ++ (g66 ++ (g67 ++ (g68 ++ (g69 ++ g70))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 7 9 rowsN (all_append d1 (all_append d2 (all_append d3 (all_append d4 (all_append d5 (all_append d6 (all_append d7 (all_append d8 (all_append d9 (all_append d10 (all_append d11 (all_append d12 (all_append d13 (all_append d14 (all_append d15 (all_append d16 (all_append d17 (all_append d18 (all_append d19 (all_append d20 (all_append d21 (all_append d22 (all_append d23 (all_append d24 (all_append d25 (all_append d26 (all_append d27 (all_append d28 (all_append d29 (all_append d30 (all_append d31 (all_append d32 (all_append d33 (all_append d34 (all_append d35 (all_append d36 (all_append d37 (all_append d38 (all_append d39 (all_append d40 (all_append d41 (all_append d42 (all_append d43 (all_append d44 (all_append d45 (all_append d46 (all_append d47 (all_append d48 (all_append d49 (all_append d50 (all_append d51 (all_append d52 (all_append d53 (all_append d54 (all_append d55 (all_append d56 (all_append d57 (all_append d58 (all_append d59 (all_append d60 (all_append d61 (all_append d62 (all_append d63 (all_append d64 (all_append d65 (all_append d66 (all_append d67 (all_append d68 (all_append d69 d70))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

theorem reject : search 9 rows = false :=
  search_of_fast 9 rows (by rw [rows_nat]; exact rejectN)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 160, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

def Below (w v : List Bool) : Prop :=
  w.length = v.length ∧ ∀ i, w.getD i false = true → v.getD i false = true

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

theorem below_snoc {w v : List Bool} (h : Below w v) {c e : Bool} (hc : c = true → e = true) :
    Below (w ++ [c]) (v ++ [e]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_trichotomy i w.length with lt | eq | gt
  · rw [List.getD_append _ _ _ _ lt] at hi
    rw [List.getD_append _ _ _ _ (h.1 ▸ lt)]
    exact h.2 i hi
  · subst eq
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)] at hi
    rw [h.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero] at hi ⊢
    exact hc hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem below_step {w v : List Bool} (h : Below w v) (g : Gate) (hg : plain g) :
    Below (step w g) (step v g) := by
  apply below_snoc h
  rcases hg with e | e
  · rw [e]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro all x ⟨j, hj, rfl⟩
    exact h.2 j (all _ ⟨j, hj, rfl⟩)
  · rw [e]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hx⟩

theorem below_fold (gs : List Gate) (hg : ∀ g ∈ gs, plain g) :
    ∀ {w v : List Bool}, Below w v → Below (gs.foldl step w) (gs.foldl step v) := by
  induction gs with
  | nil => intro w v h; exact h
  | cons g gs ih =>
    intro w v h
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (below_step h g (hg g List.mem_cons_self))

theorem below_inputs {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, dite_true, Option.getD_some] at hi ⊢
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem eval_fold (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (gs.foldl step x).getD o false := rfl

theorem no_not {n : ℕ} (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, plain g)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨gs, o⟩ (List.ofFn x) = true) : Circuit.eval ⟨gs, o⟩ (List.ofFn y) = true := by
  rw [eval_fold] at hx ⊢
  exact (below_fold gs hg (below_inputs x y hxy)).2 o hx

def reads (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem reads_below (g : Gate) {w v : List Bool} (h : Below w v) (hr : reads g w = true) :
    reads g v = true := by
  unfold reads at hr ⊢
  cases hi : g.inputs with
  | nil => rw [hi] at hr; simp at hr
  | cons a rest =>
    rw [hi] at hr
    simp only [List.map_cons, List.headD_cons] at hr ⊢
    exact h.2 a hr

theorem one_drop {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = true)
    (hy : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn y) = false) :
    reads g (pre.foldl step (List.ofFn x)) = false ∧ reads g (pre.foldl step (List.ofFn y)) = true := by
  have early := below_fold pre hpre (below_inputs x y hxy)
  rw [eval_fold, List.foldl_append, List.foldl_cons] at hx hy
  have shape (w : List Bool) : step w g = w ++ [!reads g w] := by
    simp only [step, hg, GateOp.eval, reads]
  rw [shape] at hx hy
  cases rx : reads g (pre.foldl step (List.ofFn x)) <;>
    cases ry : reads g (pre.foldl step (List.ofFn y))
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !false) (e := !false) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)
  · exact ⟨rfl, rfl⟩
  · rw [reads_below g early rx] at ry
    exact absurd ry (by simp)
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !true) (e := !true) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)

theorem two_drops {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x1 x2 x3 x4 : Fin n → Bool)
    (h12 : ∀ j, x1 j = true → x2 j = true) (h23 : ∀ j, x2 j = true → x3 j = true)
    (h34 : ∀ j, x3 j = true → x4 j = true)
    (e1 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x1) = true)
    (e2 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x2) = false)
    (e3 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x3) = true)
    (e4 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x4) = false) : False := by
  have a := (one_drop pre post g o hg hpre hpost x1 x2 h12 e1 e2).2
  have b := (one_drop pre post g o hg hpre hpost x3 x4 h34 e3 e4).1
  rw [reads_below g (below_fold pre hpre (below_inputs x2 x3 h23)) a] at b
  exact absurd b (by simp)

theorem split_not (gs : List Gate) (hl : ∀ g ∈ gs, legal g) :
    (∀ g ∈ gs, plain g) ∨
    (binaryCost gs + 1 ≤ gs.length ∧ ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ t ∈ pre, plain t) ∧ (∀ t ∈ post, plain t)) ∨
    binaryCost gs + 2 ≤ gs.length := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    have cap : binaryCost t ≤ t.length := List.length_filter_le _ _
    rcases (hl a List.mem_cons_self).1 with op | op | op
    all_goals have ih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inr (.inl ⟨by rw [cost, List.length_cons]; omega, [], a, t, rfl, op, by simp, h0⟩)
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))

def p1 : Fin 6 → Bool := fun j => Nat.testBit 10 j.val
theorem v1 : target p1 = true := by decide +kernel
def p2 : Fin 6 → Bool := fun j => Nat.testBit 14 j.val
theorem v2 : target p2 = false := by decide +kernel
def p3 : Fin 6 → Bool := fun j => Nat.testBit 31 j.val
theorem v3 : target p3 = true := by decide +kernel
def p4 : Fin 6 → Bool := fun j => Nat.testBit 63 j.val
theorem v4 : target p4 = false := by decide +kernel
theorem le12 : ∀ j, p1 j = true → p2 j = true := by decide
theorem le23 : ∀ j, p2 j = true → p3 j = true := by decide
theorem le34 : ∀ j, p3 j = true → p4 j = true := by decide

set_option maxHeartbeats 0 in
theorem lower (s : ℕ) : HasCircuitSize 6 target s → 12 ≤ s := by
  rintro ⟨⟨gs,o⟩, fits, size, computes⟩
  have low := bound_from_search rows rfl (by decide) reject sample_ok gs o fits computes
  have e1 := (computes p1).trans v1
  have e2 := (computes p2).trans v2
  have e3 := (computes p3).trans v3
  have e4 := (computes p4).trans v4
  change gs.length ≤ s at size
  rcases split_not gs fits with h0 | ⟨_, pre, g, post, eq, hg, hpre, hpost⟩ | h2
  · have e := no_not gs o h0 p1 p2 le12 e1
    exact (Bool.false_ne_true (e2.symm.trans e)).elim
  · exact (two_drops pre post g o hg hpre hpost p1 p2 p3 p4 le12 le23 le34
      (by simpa [eq] using e1) (by simpa [eq] using e2)
      (by simpa [eq] using e3) (by simpa [eq] using e4)).elim
  · omega

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [12, 8]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 10]⟩], 17⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.Exact139106

theorem PEqualNP.Outside.Exact139106 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (430717921945890730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (430717921945890730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.Exact139106.upper, PEqualNP.Outside.Exact139106.lower⟩
