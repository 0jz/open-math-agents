import OMAStatements.S_mo_488320
import Mathlib

namespace OMA.D488

open MeasureTheory Set Filter

noncomputable def T (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 + ‖y‖)⁻¹ * ∫ s, f s ∂(volume.restrict (Icc (0:ℝ) 1))

theorem hint {f : ℝ → ℝ} (hf : OMA.S_mo_488320.LocalP 1 f) :
    Integrable f (volume.restrict (Icc (0:ℝ) 1)) := by
  have h := hf 0 1
  rw [ENNReal.ofReal_one] at h
  exact memLp_one_iff_integrable.1 h

theorem hT : OMA.S_mo_488320.LocalOperator 1 T := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    funext y
    simp only [T, Pi.add_apply]
    rw [integral_add (hint hf) (hint hg)]
    ring
  · intro c f hf
    funext y
    simp only [T, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    ring
  · intro f g hf hg hfg
    funext y
    simp only [T]
    rw [integral_congr_ae (ae_restrict_of_ae hfg)]
  · intro f hf
    constructor
    · show Continuous (fun y : ℝ => (1 + ‖y‖)⁻¹ * ∫ s, f s ∂(volume.restrict (Icc (0:ℝ) 1)))
      exact ((continuous_const.add continuous_norm).inv₀ (fun y => (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg y))).ne')).mul
        continuous_const
    · show Tendsto (fun y : ℝ => (1 + ‖y‖)⁻¹ * ∫ s, f s ∂(volume.restrict (Icc (0:ℝ) 1)))
        (cocompact ℝ) (nhds 0)
      have h1 : Tendsto (fun y : ℝ => (1 + ‖y‖)⁻¹) (cocompact ℝ) (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop)
      have h2 := h1.mul_const (∫ s, f s ∂(volume.restrict (Icc (0:ℝ) 1)))
      rw [zero_mul] at h2
      exact h2
  · refine ⟨0, 1, 1, zero_le_one, ?_⟩
    intro f hf y
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm (hint hf).aestronglyMeasurable, one_mul]
    simp only [T]
    rw [abs_mul]
    have h1 : |(1 + ‖y‖)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg y])
    have h2 : |∫ s, f s ∂(volume.restrict (Icc (0:ℝ) 1))| ≤
        ∫ s, ‖f s‖ ∂(volume.restrict (Icc (0:ℝ) 1)) := norm_integral_le_integral_norm f
    calc |(1 + ‖y‖)⁻¹| * |∫ s, f s ∂(volume.restrict (Icc (0:ℝ) 1))|
        ≤ 1 * ∫ s, ‖f s‖ ∂(volume.restrict (Icc (0:ℝ) 1)) :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = ∫ s, ‖f s‖ ∂(volume.restrict (Icc (0:ℝ) 1)) := one_mul _

end OMA.D488

open MeasureTheory Set Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488320.main) := by
  intro h
  obtain ⟨K, hK, hF⟩ := h 1 le_rfl OMA.D488.T OMA.D488.hT
  have hP : OMA.S_mo_488320.PlaneP 1 (fun _ _ => (1:ℝ)) := by
    intro a b c d
    exact memLp_const 1
  have hO : OMA.S_mo_488320.squareOsc (fun _ _ => (1:ℝ)) 0 := by
    intro a b l hl
    exact ⟨1, by simp⟩
  obtain ⟨-, h2⟩ := hF (fun _ _ => 1) 0 hP le_rfl hO
  obtain ⟨c, hc⟩ := h2 0 0 1 one_pos
  have hT1 : ∀ x y : ℝ, OMA.S_mo_488320.tensor OMA.D488.T (fun _ _ => (1:ℝ)) x y
      = (1 + ‖y‖)⁻¹ := by
    intro x y
    simp [OMA.S_mo_488320.tensor, OMA.D488.T]
  simp only [hT1] at hc
  simp only [intervalIntegral.integral_const, zero_add, sub_zero, one_smul, mul_zero,
    zero_mul] at hc
  have hcont : Continuous (fun y : ℝ => |(1 + ‖y‖)⁻¹ - c|) :=
    ((((continuous_const.add continuous_norm).inv₀ (fun y => (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg y))).ne')).sub
      continuous_const)).abs
  have hnn : ∀ y : ℝ, 0 ≤ |(1 + ‖y‖)⁻¹ - c| := fun y => abs_nonneg _
  have h0 : ∫ y in (0:ℝ)..1, |(1 + ‖y‖)⁻¹ - c| = 0 :=
    le_antisymm hc (intervalIntegral.integral_nonneg zero_le_one (fun y _ => hnn y))
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (Eventually.of_forall hnn) (hcont.intervalIntegrable _ _)] at h0
  have hE := Measure.eqOn_Ioc_of_ae_eq volume h0 hcont.continuousOn continuousOn_const
  have e1 := hE (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨one_pos, le_rfl⟩)
  have e2 := hE (show (1/2:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  simp only [Pi.zero_apply, abs_eq_zero, Real.norm_eq_abs] at e1 e2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at e2
  rw [abs_one] at e1
  norm_num at e1 e2
  linarith
