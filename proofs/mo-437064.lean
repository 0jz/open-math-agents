import OMAStatements.S_mo_437064
import Mathlib

open MeasureTheory ProbabilityTheory Real in
lemma OMA.pdf_id (v : NNReal) (hv : v ≠ 0) (x d : ℝ) :
    gaussianPDFReal 0 v x * gaussianPDFReal 0 v (x + d)
      = gaussianPDFReal 0 (2 * v) d * gaussianPDFReal (-d / 2) (v / 2) x := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  simp only [gaussianPDFReal, sub_zero]
  push_cast
  have hs : √(2 * π * (2 * v)) * √(2 * π * (v / 2)) = √(2 * π * v) * √(2 * π * v) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have he : -x ^ 2 / (2 * v) + -(x + d) ^ 2 / (2 * v)
      = -d ^ 2 / (2 * (2 * v)) + -(x - -d / 2) ^ 2 / (2 * (v / 2)) := by
    field_simp; ring
  calc _ = (√(2 * π * v) * √(2 * π * v))⁻¹ * rexp (-x ^ 2 / (2 * v) + -(x + d) ^ 2 / (2 * v)) := by
        rw [Real.exp_add, mul_inv]; ring
    _ = (√(2 * π * (2 * v)) * √(2 * π * (v / 2)))⁻¹
          * rexp (-d ^ 2 / (2 * (2 * v)) + -(x - -d / 2) ^ 2 / (2 * (v / 2))) := by rw [hs, he]
    _ = _ := by rw [Real.exp_add, mul_inv]; ring

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d ν C f
  have hv2 : v / 2 ≠ 0 := by positivity
  have hfm : Measurable f := by
    have hmono : Monotone (fun x : ℝ => gaussianReal 0 v (Iic (x + d))) := by
      intro a b hab
      exact measure_mono (Iic_subset_Iic.2 (by linarith))
    exact hmono.measurable.pow_const r
  have hf1 : ∀ x, f x ≤ 1 := fun x => pow_le_one' prob_le_one r
  have hC : C ≠ ⊤ := by
    simp only [C, gaussianPDF]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hmain : OMA.S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) := by
    have hν : ν = volume.withDensity (gaussianPDF (-d / 2) (v / 2)) :=
      gaussianReal_of_var_ne_zero _ hv2
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfm,
      ← lintegral_const_mul' _ _ hC]
    unfold OMA.S_mo_437064.convolution
    refine lintegral_congr fun x => ?_
    have hp : gaussianPDF 0 v x * gaussianPDF 0 v (x + d)
        = gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
      simp only [gaussianPDF]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), OMA.pdf_id v hv x d]
    simp only [C, f, Pi.mul_apply]
    calc gaussianPDF 0 v x * ((r + 1 : ℕ) * gaussianPDF 0 v (x + d) * OMA.S_mo_437064.cdf v (x + d) ^ r)
        = (r + 1 : ℕ) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * OMA.S_mo_437064.cdf v (x + d) ^ r := by ring
      _ = _ := by rw [hp]; ring
  refine ⟨hmain, fun S hS => ⟨?_, ?_⟩⟩
  · rw [hmain]
    gcongr
    exact Measure.restrict_le_self
  · rw [hmain, ← lintegral_add_compl f hS, mul_add]
    gcongr
    calc ∫⁻ x in Sᶜ, f x ∂ν ≤ ∫⁻ x in Sᶜ, 1 ∂ν := lintegral_mono hf1
      _ = ν Sᶜ := setLIntegral_one _
