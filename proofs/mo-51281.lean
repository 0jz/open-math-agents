import OMAStatements.S_mo_51281
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_51281.main := by
  intro Ω inst μ _ R hR hint s hs
  simp only
  set Z : ℝ := ∫ x, Real.exp (-R x) ∂μ with hZ
  have hm : MeasurableSpace.comap R inferInstance ≤ inst := hR.comap_le
  set D : Ω → ℝ := fun x => Real.exp (-R x) / Z with hD_def
  have hDint : Integrable D μ := hint.div_const _
  have hRm : Measurable[MeasurableSpace.comap R inferInstance] R :=
    Measurable.of_comap_le le_rfl
  have hDm : StronglyMeasurable[MeasurableSpace.comap R inferInstance] D := by
    have : Measurable[MeasurableSpace.comap R inferInstance] D := by
      have h1 : Measurable (fun y : ℝ => Real.exp (-y) / Z) := by fun_prop
      exact h1.comp hRm
    exact this.stronglyMeasurable
  have hDs : (fun x => D x * s.indicator (fun _ => (1 : ℝ)) x) = s.indicator D := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  have hprod : Integrable (D * s.indicator (fun _ => (1 : ℝ))) μ := by
    change Integrable (fun x => D x * s.indicator (fun _ => (1 : ℝ)) x) μ
    rw [hDs]
    exact hDint.indicator hs
  have hind : Integrable (s.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (m := MeasurableSpace.comap R inferInstance) (μ := μ) hDm hprod hind
  rw [integral_tilted]
  have step1 : ∫ x, (Real.exp (-R x) / ∫ x, Real.exp (-R x) ∂μ) •
      (μ[s.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap R inferInstance]) x ∂μ
      = ∫ x, (D * μ[s.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap R inferInstance]) x
        ∂μ := by
    rfl
  rw [step1, ← integral_congr_ae hpull, integral_condExp hm]
  change _ = ∫ x, D x * s.indicator (fun _ => (1 : ℝ)) x ∂μ
  rw [hDs, integral_indicator hs, tilted_apply_eq_ofReal_integral' _ hs]
  rw [ENNReal.toReal_ofReal]
  apply setIntegral_nonneg hs
  intro x _
  have : 0 ≤ Z := integral_nonneg (fun x => (Real.exp_pos _).le)
  positivity
