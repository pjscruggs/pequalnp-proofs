import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.ToFinsupp
import Mathlib.Tactic.FinCases

/-!
# A local lower bound for the six-vertex, twelve-edge clique test

Number the edges of K6 by increasing larger endpoint, then by increasing
smaller endpoint. Pair the vertices as (2,5), (1,4), (0,3). Each paired
test recognizes whether at least one of its two vertices has all five
incident edges present. The full circuit joins the three tests by OR.

Fix two of the tests exactly as wired in `bank`. The replacement for the
third may use any of the fifteen input pins and all sixteen wires from
the fixed tests. For each choice of the third test, nine pairs of graphs
differ in the required direction on only one available input signal each.
`branch_minimum` shows that all nine signals are needed and that the
replacement therefore costs at least eight binary gates. The three
choices use different fixed wires.

Each step assigns an AND or OR of two wires to a named wire, then runs
the remaining program. The output is a single wire. Reuse and overwriting
are allowed. All external wires other than the 31 specified inputs and
shared intermediate values are grounded.
-/
namespace CliqueRepair
abbrev State := ℕ → Bool

inductive Program : ℕ → (State → Bool) → Prop where
  | read (i : ℕ) : Program 0 (fun x => x i)
  | gate {k : ℕ} {f : State → Bool} (tail : Program k f) (w a b : ℕ) (isAnd : Bool) :
      Program (k+1) (fun x => f (Function.update x w
        (if isAnd then x a && x b else x a || x b)))

def On (S : Finset ℕ) (x y : State) : Prop := ∀ i ∈ S, x i = true → y i = true

theorem small_support {k : ℕ} {f : State → Bool} (P : Program k f) :
    ∃ S : Finset ℕ, S.card ≤ k+1 ∧ ∀ x y, On S x y → f x = true → f y = true := by
  induction P with
  | read i => exact ⟨{i}, by simp, fun _ _ h => h i (by simp)⟩
  | @gate k f tail w a b op ih =>
    obtain ⟨S,hc,hm⟩ := ih
    by_cases hit : w ∈ S
    · let T := insert a (insert b (S.erase w))
      refine ⟨T, ?_, ?_⟩
      · have h1 := Finset.card_insert_le a (insert b (S.erase w))
        have h2 := Finset.card_insert_le b (S.erase w)
        have h3 := Finset.card_erase_of_mem hit
        dsimp [T]; omega
      · intro x y hxy
        apply hm
        intro i hi
        by_cases eq : i = w
        · subst i
          simp only [Function.update_self]
          have ha := hxy a (by simp [T])
          have hb := hxy b (by simp [T])
          cases op <;> simp_all; tauto
        · simp only [Function.update_of_ne eq]
          exact hxy i (by simp [T,eq,hi])
    · refine ⟨S, by omega, ?_⟩
      intro x y hxy
      apply hm
      intro i hi
      have ne : i ≠ w := by rintro rfl; exact hit hi
      simpa [Function.update_of_ne ne] using hxy i hi

structure Sample where
  pin : ℕ
  pos : ℕ
  neg : ℕ
  deriving DecidableEq

def bank (x : ℕ) : List Bool :=
  let ins := (List.range 15).map (fun i => x.testBit i)
  let gates : List (Bool × ℕ × ℕ) := [(true, 5, 2), (true, 8, 1), (true, 15, 16), (true, 13, 11), (true, 14, 10), (true, 18, 19), (false, 17, 20), (true, 12, 21), (true, 2, 11), (true, 23, 0), (true, 24, 4), (true, 6, 8), (true, 9, 14), (true, 26, 27), (false, 25, 28), (true, 7, 29), (true, 10, 1), (true, 6, 31), (true, 32, 0), (true, 4, 13), (true, 34, 9), (true, 5, 35), (false, 33, 36), (true, 3, 37)]
  gates.foldl (fun (v : List Bool) (g : Bool × ℕ × ℕ) =>
    let l := v[g.2.1]?.getD false
    let r := v[g.2.2]?.getD false
    v ++ [if g.1 then l && r else l || r]) ins

def clique (x : ℕ) : Bool :=
  ([63, 455, 7175, 729, 11289, 19649, 874, 13354, 21826, 26184, 948, 14388, 22916, 27280, 29472] : List ℕ).any (fun m => (x &&& m) == m)
def legal (x : ℕ) : Prop :=
  x < 32768 ∧ ((List.range 15).filter (fun i => x.testBit i)).length = 12
instance (x : ℕ) : Decidable (legal x) := by unfold legal; infer_instance

def sources : Fin 3 → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
  | 1 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37, 38]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

def examples : Fin 3 → List Sample
  | 0 => [⟨12,16303,28591⟩, ⟨13,32683,24507⟩, ⟨5,23423,31583⟩, ⟨14,32243,16371⟩, ⟨8,31663,31471⟩, ⟨11,32667,30623⟩, ⟨10,32605,31583⟩, ⟨2,29183,31227⟩, ⟨1,29183,30205⟩]
  | 1 => [⟨8,31725,31471⟩, ⟨7,15327,31583⟩, ⟨9,23547,31227⟩, ⟨14,31731,16371⟩, ⟨6,29663,30623⟩, ⟨0,27135,28158⟩, ⟨11,24479,30623⟩, ⟨4,23295,31471⟩, ⟨2,31199,31227⟩]
  | _ => [⟨4,29439,31471⟩, ⟨5,31611,31583⟩, ⟨3,14079,30455⟩, ⟨13,30651,24507⟩, ⟨9,15355,31227⟩, ⟨0,26111,28158⟩, ⟨6,30431,30623⟩, ⟨10,16223,31583⟩, ⟨1,29951,30205⟩]

def others : Fin 3 → List ℕ
  | 0 => [30, 38]
  | 1 => [22, 38]
  | _ => [22, 30]

def active (b : Fin 3) (x : ℕ) : Finset ℕ :=
  let w := bank x
  let src := sources b
  (Finset.range src.length).filter (fun i => w[(src[i]?.getD 0)]?.getD false)
def frozen (b : Fin 3) (x : ℕ) : Bool :=
  let w := bank x
  (others b).any (fun i => w[i]?.getD false)
def state (s : Finset ℕ) : State := fun i => decide (i ∈ s)
def correct (b : Fin 3) (f : State → Bool) : Prop :=
  ∀ x, legal x → (f (state (active b x)) || frozen b x) = clique x

def certified (b : Fin 3) (c : Sample) : Prop :=
  legal c.pos ∧ legal c.neg ∧
  clique c.pos = true ∧ clique c.neg = false ∧
  frozen b c.pos = false ∧ frozen b c.neg = false ∧
  active b c.pos \ active b c.neg = {c.pin}
instance (b : Fin 3) (c : Sample) : Decidable (certified b c) := by
  unfold certified; infer_instance

set_option maxRecDepth 8192 in
theorem certificates (b : Fin 3) :
    (∀ c ∈ examples b, certified b c) ∧
    ((examples b).map Sample.pin).toFinset.card = 9 := by
  fin_cases b <;> decide +kernel

/-- With two paired tests and all their intermediate wires available for free,
any correct monotone replacement of the third test needs at least eight binary gates. -/
theorem branch_minimum {k : ℕ} {f : State → Bool} (b : Fin 3)
    (P : Program k f) (H : correct b f) : 8 ≤ k := by
  obtain ⟨S,hc,hm⟩ := small_support P
  obtain ⟨valid,nine⟩ := certificates b
  have subset : ((examples b).map Sample.pin).toFinset ⊆ S := by
    intro i hi
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨lp,ln,cp,cn,fp,fn,diff⟩ := valid c mem
    have hp := H c.pos lp
    have hn := H c.neg ln
    simp only [fp,cp,Bool.or_false] at hp
    simp only [fn,cn,Bool.or_false] at hn
    by_contra h
    have hxy : On S (state (active b c.pos)) (state (active b c.neg)) := by
      intro j hj hja
      simp only [state,decide_eq_true_eq] at hja ⊢
      by_contra hneg
      have hd := Finset.mem_sdiff.mpr ⟨hja,hneg⟩
      rw [diff, Finset.mem_singleton] at hd
      exact h (hd ▸ hj)
    have contra := hm _ _ hxy hp
    simp [hn] at contra
  have := Finset.card_le_card subset
  omega
end CliqueRepair
