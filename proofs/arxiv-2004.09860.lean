import OMAStatements.S_arxiv_2004_09860

open MeasureTheory OMA.S_arxiv_2004_09860

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main := by
  intro S L hmono hlip _ oldCapillary newNonwet newWet dt hdt
  dsimp only
  set p1 : ℝ := newNonwet - newWet
  set p0 : ℝ := oldCapillary
  constructor
  · field_simp [hdt.ne']
    ring
  · have hAC : ∀ a b : ℝ, AbsolutelyContinuousOnInterval S a b := fun a b =>
      (hlip.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
    have hderiv_nonneg : ∀ z : ℝ, 0 ≤ deriv S z := fun z => hmono.deriv_nonneg
    have hint_zderiv : ∀ a b : ℝ, IntervalIntegrable (fun z => z * deriv S z) volume a b :=
      fun a b => (hAC a b).intervalIntegrable_deriv.continuousOn_mul continuous_id.continuousOn
        |>.congr (fun z _ => by simp [mul_comm])
    have hcap_diff : capillaryEnergy S p1 - capillaryEnergy S p0 =
        ∫ z in p0..p1, z * deriv S z := by
      unfold capillaryEnergy
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hint_zderiv 0 p0) (hint_zderiv p0 p1)
      linarith
    have hmain_int : ∫ z in p0..p1, z * deriv S z ≤ p1 * (S p1 - S p0) := by
      have hftc : ∫ z in p0..p1, deriv S z = S p1 - S p0 := (hAC p0 p1).integral_deriv_eq_sub
      rcases le_total p0 p1 with hle | hle
      · calc ∫ z in p0..p1, z * deriv S z
            ≤ ∫ z in p0..p1, p1 * deriv S z := by
              refine intervalIntegral.integral_mono_on hle (hint_zderiv p0 p1)
                ((hAC p0 p1).intervalIntegrable_deriv.const_mul p1) fun z hz => ?_
              exact mul_le_mul_of_nonneg_right hz.2 (hderiv_nonneg z)
          _ = p1 * ∫ z in p0..p1, deriv S z := intervalIntegral.integral_const_mul _ _
          _ = p1 * (S p1 - S p0) := by rw [hftc]
      · have hftc_rev : ∫ z in p1..p0, deriv S z = S p0 - S p1 :=
          (hAC p1 p0).integral_deriv_eq_sub
        have hge : p1 * (S p0 - S p1) ≤ ∫ z in p1..p0, z * deriv S z := by
          calc p1 * (S p0 - S p1)
              = p1 * ∫ z in p1..p0, deriv S z := by rw [hftc_rev]
            _ = ∫ z in p1..p0, p1 * deriv S z := (intervalIntegral.integral_const_mul _ _).symm
            _ ≤ ∫ z in p1..p0, z * deriv S z := by
                refine intervalIntegral.integral_mono_on hle
                  ((hAC p1 p0).intervalIntegrable_deriv.const_mul p1) (hint_zderiv p1 p0)
                  fun z hz => ?_
                exact mul_le_mul_of_nonneg_right hz.1 (hderiv_nonneg z)
        rw [intervalIntegral.integral_symm p1 p0]
        linarith
    rw [hcap_diff, mul_div_assoc']
    exact div_le_div_of_nonneg_right hmain_int hdt.le
