import OMAStatements.S_mo_466197
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs
  let R := MvPolynomial (Fin d) k
  let f := MvPolynomial.aeval (R := k) a
  letI : Algebra R A := f.toRingHom.toAlgebra
  change (Function.Injective f ∧ Module.Finite R A) ↔ ∀ x ∈ s, IsIntegral R x
  constructor
  · rintro ⟨_, h⟩ x _
    exact IsIntegral.of_finite R x
  · intro h
    refine ⟨ha, ?_⟩
    have ht : Algebra.adjoin R (s : Set A) = ⊤ := by
      apply top_unique
      intro x _
      have hx : x ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin hy
      | algebraMap r => exact (show f (C r) ∈ Algebra.adjoin R (s : Set A) from (Algebra.adjoin R (s : Set A)).algebraMap_mem (C r)) |> (by simpa [f] using ·)
      | add _ _ _ _ h₁ h₂ => exact add_mem (h₁ trivial) (h₂ trivial)
      | mul _ _ _ _ h₁ h₂ => exact mul_mem (h₁ trivial) (h₂ trivial)
    haveI : Algebra.FiniteType R A := ⟨s, ht⟩
    haveI : Algebra.IsIntegral R A := ⟨by
      intro x
      have hx : x ∈ Algebra.adjoin R (s : Set A) := by rw [ht]; trivial
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact h y hy
      | algebraMap r => exact isIntegral_algebraMap
      | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
      | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂⟩
    exact Algebra.IsIntegral.finite
