import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro h n hn p δ hp hδ hmax
  have hcrit : (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ := (le_max_left _ _).trans_lt hmax
  obtain ⟨C, hC⟩ := h n hn p δ hp hδ hcrit
  refine ⟨(C : ℝ≥0), fun f => ?_⟩
  have hP0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  set L := eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume
  by_cases hL0 : L = 0
  · have hae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hP0).mp hL0
    have hf0 : (f : EuclideanSpace ℝ (Fin n) → ℂ) = 0 :=
      (f.continuous.ae_eq_iff_eq volume continuous_zero).mp hae
    have hLHS0 : eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) *
          𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ)) (ENNReal.ofReal p) volume = 0 := by
      have hzero : (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) = 0 := by
        ext ξ
        rw [hf0]
        simp [Real.fourier_eq']
      rw [hzero]
      have hinv0 : 𝓕⁻ (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
        ext x
        simp [Real.fourierInv_eq']
      rw [hinv0, eLpNorm_zero]
    rw [hLHS0]
    exact zero_le
  · have hLtop : L ≠ ⊤ := (f.memLp (ENNReal.ofReal p) volume).eLpNorm_ne_top
    set c : ℝ := L.toReal⁻¹
    have hL_pos : 0 < L.toReal := ENNReal.toReal_pos hL0 hLtop
    have hc_pos : 0 < c := inv_pos.mpr hL_pos
    have hc_enorm : ‖(c : ℂ)‖ₑ = L⁻¹ := by
      rw [enorm_eq_nnnorm, Complex.nnnorm_real, Real.nnnorm_of_nonneg hc_pos.le,
        ← ENNReal.ofReal_eq_coe_nnreal hc_pos.le, ENNReal.ofReal_inv_of_pos hL_pos,
        ENNReal.ofReal_toReal hLtop]
    let g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := (c : ℂ) • f
    have hg_coe : (g : EuclideanSpace ℝ (Fin n) → ℂ) =
        (c : ℂ) • (f : EuclideanSpace ℝ (Fin n) → ℂ) := rfl
    have hg_norm : eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 := by
      rw [hg_coe, eLpNorm_const_smul, hc_enorm]
      exact ENNReal.inv_mul_cancel hL0 hLtop
    have hg_bound := hC g hg_norm
    have hfour_g : ∀ ξ, 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) ξ =
        (c : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
      intro ξ
      simp_rw [Real.fourier_eq', hg_coe, Pi.smul_apply, smul_eq_mul]
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      ext y
      ring
    have hTf_eq : 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) *
            𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =
        (c : ℂ) • 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Real.fourierInv_eq', Real.fourierInv_eq', ← MeasureTheory.integral_const_mul]
      congr 1
      ext ξ
      rw [hfour_g]
      ring
    rw [hTf_eq, eLpNorm_const_smul, hc_enorm] at hg_bound
    have hmul := mul_le_mul_of_nonneg_left hg_bound (zero_le (a := L))
    rw [← mul_assoc, ENNReal.mul_inv_cancel hL0 hLtop, one_mul, mul_comm L] at hmul
    simpa [ENNReal.coe_natCast] using hmul
