import OMAStatements.S_mo_238887
import Mathlib

open MeasureTheory ProbabilityTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_238887.main := by
  intro Y _ ν _ κ _ estimate he hd hi hh hU
  have hmeas : Measurable (fun p : Y × ℝ => ENNReal.ofReal ((p.2 - estimate p.1)^2)) := by
    have : Measurable (fun p : Y × ℝ => (p.2 - estimate p.1)^2) :=
      (measurable_snd.sub (he.comp measurable_fst)).pow_const 2
    exact ENNReal.measurable_ofReal.comp this
  rw [Measure.lintegral_compProd hmeas]
  set H : Y → ℝ := fun y => OMA.S_mo_238887.differentialEntropy (κ y) with hH
  have step1 : ∫⁻ y, ENNReal.ofReal (OMA.S_mo_238887.entropyBound (H y)) ∂ν ≤
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((x - estimate y)^2) ∂(κ y) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [hd, hi] with y hy1 hy2
    exact hU (κ y) hy1 hy2 (estimate y)
  refine le_trans ?_ step1
  have hc : (0 : ℝ) < (2 * Real.pi * Real.exp 1)⁻¹ := by positivity
  set G : Y → ℝ := fun y => Real.exp (2 * H y) with hG
  have hGm : AEStronglyMeasurable G ν :=
    Real.continuous_exp.comp_aestronglyMeasurable (hh.aestronglyMeasurable.const_mul 2)
  have hEq : ∀ y, OMA.S_mo_238887.entropyBound (H y) = (2 * Real.pi * Real.exp 1)⁻¹ * G y :=
    fun y => rfl
  by_cases hGi : Integrable G ν
  · have hJ : Real.exp (∫ y, 2 * H y ∂ν) ≤ ∫ y, Real.exp (2 * H y) ∂ν :=
      ConvexOn.map_integral_le (μ := ν) (f := fun y => 2 * H y) (g := Real.exp) (s := Set.univ)
        convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hh.const_mul 2) hGi
    have hle : OMA.S_mo_238887.entropyBound (∫ y, H y ∂ν) ≤
        ∫ y, OMA.S_mo_238887.entropyBound (H y) ∂ν := by
      simp only [hEq]
      rw [integral_const_mul]
      unfold OMA.S_mo_238887.entropyBound
      rw [← integral_const_mul]
      exact mul_le_mul_of_nonneg_left hJ hc.le
    have hint : Integrable (fun y => OMA.S_mo_238887.entropyBound (H y)) ν := by
      simp only [hEq]
      exact hGi.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => by
        change (0 : ℝ) ≤ OMA.S_mo_238887.entropyBound (H y)
        rw [hEq]; exact mul_nonneg hc.le (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle
  · have htop : ∫⁻ y, ENNReal.ofReal (OMA.S_mo_238887.entropyBound (H y)) ∂ν = ⊤ := by
      by_contra hne
      apply hGi
      have hint : Integrable (fun y => OMA.S_mo_238887.entropyBound (H y)) ν := by
        refine ⟨?_, ?_⟩
        · simp only [hEq]
          exact hGm.const_mul _
        · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => by
            rw [hEq]; exact mul_nonneg hc.le (Real.exp_pos _).le)]
          exact lt_top_iff_ne_top.mpr hne
      have := hint.const_mul (2 * Real.pi * Real.exp 1)
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [hEq]
      field_simp
    rw [htop]
    exact le_top
