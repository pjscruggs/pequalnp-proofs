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


#print axioms not_pcRefutable_of_pseudoReduction
end MajPCField
