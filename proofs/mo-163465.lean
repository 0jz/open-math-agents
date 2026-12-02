import OMAStatements.S_mo_163465
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ hnn hi1 hi2 hm t ht
  have hint : ∀ c : ℝ, Integrable (fun x : ℝ => (x - c) ^ 2) P := by
    intro c
    have : (fun x : ℝ => (x - c) ^ 2) = fun x => x ^ 2 - (2 * c) * x + c ^ 2 := by
      funext x; ring
    rw [this]
    exact ((hi2.sub (hi1.const_mul (2 * c))).add (integrable_const _))
  have hm' : OMA.S_mo_163465.mean P = ∫ x, x ∂P := rfl
  have hsA : ∀ c : ℝ, OMA.S_mo_163465.secondAbout P c = ∫ x, (x - c) ^ 2 ∂P := fun c => rfl
  have hts : OMA.S_mo_163465.tailShare P t =
      (∫ x in Set.Ici t, x ∂P) / OMA.S_mo_163465.mean P := rfl
  set m := OMA.S_mo_163465.mean P with hmdef
  have hI0 : 0 ≤ ∫ x in Set.Ici t, x ∂P := by
    apply setIntegral_nonneg measurableSet_Ici
    intro x hx; exact le_trans ht hx
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hts]; exact div_nonneg hI0 hm.le
  · rw [hts, div_le_one hm, hm']
    exact setIntegral_le_integral hi1 hnn
  · intro a ha hat
    rw [hts, hsA]
    have hta : 0 < t - a := by linarith
    have key : (∫ x in Set.Ici t, x ∂P) ≤ ∫ x, t * (x - a) ^ 2 / (t - a) ^ 2 ∂P := by
      have hg : Integrable (fun x : ℝ => t * (x - a) ^ 2 / (t - a) ^ 2) P :=
        ((hint a).const_mul t).div_const _
      calc (∫ x in Set.Ici t, x ∂P) ≤ ∫ x in Set.Ici t, t * (x - a) ^ 2 / (t - a) ^ 2 ∂P := by
            apply setIntegral_mono_on hi1.integrableOn hg.integrableOn measurableSet_Ici
            intro x hx
            simp only [Set.mem_Ici] at hx
            rw [le_div_iff₀ (by positivity)]
            nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (show a ^ 2 ≤ t * x by nlinarith))]
        _ ≤ _ := by
            apply setIntegral_le_integral hg
            exact Filter.Eventually.of_forall (fun x => by positivity)
    have e : (∫ x, t * (x - a) ^ 2 / (t - a) ^ 2 ∂P) = t * (∫ x, (x - a) ^ 2 ∂P) / (t - a) ^ 2 := by
      rw [integral_div, integral_const_mul]
    rw [e] at key
    rw [show t * (∫ x, (x - a) ^ 2 ∂P) / ((t - a) ^ 2 * m) =
      (t * (∫ x, (x - a) ^ 2 ∂P) / (t - a) ^ 2) / m by rw [div_div]]
    exact div_le_div_of_nonneg_right key hm.le
  · intro b hbt
    rw [hts, hsA]
    have hbt' : 0 < b - t := by linarith
    have hg : Integrable (fun x : ℝ => t * (x - b) ^ 2 / (b - t) ^ 2) P :=
      ((hint b).const_mul t).div_const _
    have key : (∫ x in Set.Iio t, x ∂P) ≤ ∫ x, t * (x - b) ^ 2 / (b - t) ^ 2 ∂P := by
      calc (∫ x in Set.Iio t, x ∂P) ≤ ∫ x in Set.Iio t, t * (x - b) ^ 2 / (b - t) ^ 2 ∂P := by
            apply setIntegral_mono_on hi1.integrableOn hg.integrableOn measurableSet_Iio
            intro x hx
            simp only [Set.mem_Iio] at hx
            rw [le_div_iff₀ (by positivity)]
            rcases le_or_gt 0 x with h0 | h0
            · have h1 : (b - t) ^ 2 ≤ (x - b) ^ 2 := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_left h1 ht]
            · nlinarith [mul_nonneg ht (sq_nonneg (x - b)), sq_nonneg (b - t)]
        _ ≤ _ := by
            apply setIntegral_le_integral hg
            exact Filter.Eventually.of_forall (fun x => by positivity)
    have e : (∫ x, t * (x - b) ^ 2 / (b - t) ^ 2 ∂P) = t * (∫ x, (x - b) ^ 2 ∂P) / (b - t) ^ 2 := by
      rw [integral_div, integral_const_mul]
    rw [e] at key
    have hsplit := integral_add_compl (μ := P) (measurableSet_Ici (a := t)) hi1
    rw [Set.compl_Ici] at hsplit
    rw [show t * (∫ x, (x - b) ^ 2 ∂P) / ((b - t) ^ 2 * m) =
      (t * (∫ x, (x - b) ^ 2 ∂P) / (b - t) ^ 2) / m by rw [div_div]]
    rw [one_sub_div hm.ne']
    apply div_le_div_of_nonneg_right _ hm.le
    rw [hm']
    linarith
