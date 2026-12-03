import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

namespace OMA.BRH1

variable {n : ℕ}

theorem fourier_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    𝓕 (c • f) = c • 𝓕 f := by
  funext w
  rw [Real.fourier_eq, Pi.smul_apply, Real.fourier_eq, ← integral_smul]
  congr 1; funext v
  rw [Pi.smul_apply, smul_comm]

theorem fourierInv_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    𝓕⁻ (c • f) = c • 𝓕⁻ f := by
  funext w
  rw [Real.fourierInv_eq, Pi.smul_apply, Real.fourierInv_eq, ← integral_smul]
  congr 1; funext v
  rw [Pi.smul_apply, smul_comm]

theorem T_smul (δ : ℝ) (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (c • f) ξ) =
      c • 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
        (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 f ξ) := by
  rw [← fourierInv_smul, fourier_smul]
  congr 1; funext ξ
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

noncomputable def T (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
    (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 f ξ)

theorem T_zero (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) (hf : f =ᵐ[volume] 0) :
    T δ f = 0 := by
  have hF : 𝓕 f = 0 := by
    funext w
    rw [Real.fourier_congr_ae hf w, Pi.zero_apply, Real.fourier_eq]
    simp
  funext w
  rw [T, hF, Real.fourierInv_eq]
  simp

theorem coe_smul (c : ℂ) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    ((c • f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) : EuclideanSpace ℝ (Fin n) → ℂ) =
      c • (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
  ext x; simp

theorem main_bound (p : ℝ) (hp : 1 < p) (δ : ℝ) (C : ℕ)
    (hC : ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 →
      eLpNorm (T δ f) (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞))
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    eLpNorm (T δ f) (ENNReal.ofReal p) volume ≤
      ((C : ℝ≥0) : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume := by
  obtain ⟨N, hN⟩ : ∃ N, eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = N :=
    ⟨_, rfl⟩
  have hNtop : N ≠ ⊤ := by
    have := (SchwartzMap.eLpNorm_lt_top f (ENNReal.ofReal p) volume).ne
    rwa [hN] at this
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  rw [hN]
  rcases eq_or_ne N 0 with hN0 | hN0
  · have hf0 : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hp0).mp (hN.trans hN0)
    rw [T_zero δ _ hf0, eLpNorm_zero]
    exact zero_le
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((N.toReal)⁻¹ : ℝ) := ⟨_, rfl⟩
    have hcN : ‖c‖ₑ = N⁻¹ := by
      rw [hc, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hN0 hNtop), ENNReal.ofReal_toReal hNtop]
    have hg := hC (c • f) (by
      rw [coe_smul, eLpNorm_const_smul, hcN, hN, ENNReal.inv_mul_cancel hN0 hNtop])
    rw [coe_smul, T, T_smul, eLpNorm_const_smul, hcN] at hg
    change N⁻¹ * eLpNorm (T δ f) (ENNReal.ofReal p) volume ≤ _ at hg
    calc eLpNorm (T δ f) (ENNReal.ofReal p) volume
        = N * (N⁻¹ * eLpNorm (T δ f) (ENNReal.ofReal p) volume) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hNtop, one_mul]
      _ ≤ N * (C : ℝ≥0∞) := by gcongr
      _ = ((C : ℝ≥0) : ℝ≥0∞) * N := by rw [mul_comm]; rfl

end OMA.BRH1

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro h n hn p δ hp hδ hmax
  obtain ⟨C, hC⟩ := h n hn p δ hp hδ (lt_of_le_of_lt (le_max_left _ _) hmax)
  exact ⟨C, OMA.BRH1.main_bound p hp δ C hC⟩
