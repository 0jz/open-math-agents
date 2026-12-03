import OMAStatements.S_arxiv_2010_01458

open MeasureTheory OMA.S_arxiv_2010_01458

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hF
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub :
      ∫ b : ℝ, σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * (b : ℂ) * Complex.I) =
      Complex.exp ((ξ : ℂ) * Complex.I) *
        ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * (t : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_const_mul]
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ => Complex.exp ((ξ : ℂ) * Complex.I) *
        (σ t * Complex.exp (-(a : ℂ) * (t : ℂ) * Complex.I))) (a⁻¹ * ξ)
    rw [← hshift]
    congr 1
    funext b
    have harg : (ξ : ℂ) * Complex.I + -(a : ℂ) * ((a⁻¹ * ξ + b : ℝ) : ℂ) * Complex.I =
        -(a : ℂ) * (b : ℂ) * Complex.I := by
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      push_cast
      field_simp [haC]
      ring
    calc σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * (b : ℂ) * Complex.I)
        = σ (a⁻¹ * ξ + b) * Complex.exp ((ξ : ℂ) * Complex.I +
            -(a : ℂ) * ((a⁻¹ * ξ + b : ℝ) : ℂ) * Complex.I) := by rw [harg]
      _ = Complex.exp ((ξ : ℂ) * Complex.I) *
            (σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * ((a⁻¹ * ξ + b : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.exp_add]
          ring
  have hint_eq : ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * (t : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * activationFourier σ a := by
    unfold activationFourier
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  rw [hsub, hint_eq]
  have hden : 2 * (Real.pi : ℂ) * activationFourier σ a ≠ 0 := mul_ne_zero hpi hF
  rw [← mul_assoc, mul_comm (2 * (Real.pi : ℂ) * activationFourier σ a)⁻¹,
    mul_assoc, inv_mul_cancel₀ hden, mul_one]
