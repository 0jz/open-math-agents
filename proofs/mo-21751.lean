import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let μ₁ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all _ _)
  let μ₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom (fun _ _ => Commute.all _ _)
  let p0 : PrimeSpectrum ℂ := ⟨⊥, Ideal.isPrime_bot⟩
  let P₁ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := PrimeSpectrum.comap μ₁.toRingHom p0
  let P₂ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := PrimeSpectrum.comap μ₂.toRingHom p0
  have hsub : ∀ q₁ q₂ : PrimeSpectrum ℂ, q₁ = q₂ := by
    intro q₁ q₂
    ext x
    have h1 : q₁.asIdeal = ⊥ := Ideal.eq_bot_of_prime q₁.asIdeal
    have h2 : q₂.asIdeal = ⊥ := Ideal.eq_bot_of_prime q₂.asIdeal
    rw [h1, h2]
  have heq_img :
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom P₁,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom P₁) =
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom P₂,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom P₂) :=
    Prod.ext (hsub _ _) (hsub _ _)
  have hPeq : P₁ = P₂ := hinj heq_img
  let x : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I
  have hx1 : x ∈ P₁.asIdeal := by
    change μ₁ x ∈ (⊥ : Ideal ℂ)
    rw [Ideal.mem_bot]
    simp [x, μ₁]
  have hx2 : x ∉ P₂.asIdeal := by
    change μ₂ x ∉ (⊥ : Ideal ℂ)
    rw [Ideal.mem_bot]
    have hval : μ₂ x = 2 * Complex.I := by
      simp [x, μ₂]
      ring
    rw [hval]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [hPeq] at hx1
  exact hx2 hx1
