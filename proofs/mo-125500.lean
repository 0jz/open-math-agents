import OMAStatements.S_mo_125500
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open Real MeasureTheory Set

namespace OMA.S_mo_125500

noncomputable def shiftedMoment (a x : ℝ) : ℝ := x * exp (-2 * (x - a) ^ 2)

lemma centeredMoment (a : ℝ) : (fun x => shiftedMoment a (x + a)) =
    (fun x : ℝ => x * exp (-2 * x ^ 2) + a * exp (-2 * x ^ 2)) := by
  funext x
  simp [shiftedMoment, add_mul]

lemma shiftedMoment_integrable (a : ℝ) : Integrable (shiftedMoment a) := by
  have h : Integrable (fun x => shiftedMoment a (x + a)) := by
    rw [centeredMoment]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).add
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul a)
  have he (t : ℝ) : t + -a + a = t := by ring
  simpa only [he] using h.comp_add_right (-a)

lemma shiftedMoment_integral (a : ℝ) : (∫ x, shiftedMoment a x) = a * √(π / 2) := by
  have hodd : (∫ x : ℝ, x * exp (-2 * x ^ 2)) = 0 := by
    have h := integral_neg_eq_self (fun x : ℝ => x * exp (-2 * x ^ 2)) volume
    simp only [neg_sq, neg_mul, integral_neg] at h
    simp only [neg_mul]
    linarith
  rw [← integral_add_right_eq_self (shiftedMoment a) a, centeredMoment,
    integral_add (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2))
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul a),
    hodd, zero_add, integral_const_mul, integral_gaussian]

lemma reflected_integrable (g : ℝ → ℝ) (hg : Integrable g) : Integrable (fun x => g (-x)) := by
  simpa only [zero_sub] using (integrable_comp_sub_left g (0 : ℝ)).2 hg

lemma folded_integral (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ x in Ioi (0 : ℝ), g x + g (-x)) = ∫ x, g x := by
  rw [integral_add hg.integrableOn (reflected_integrable g hg).integrableOn,
    integral_comp_neg_Ioi, neg_zero, ← compl_Ioi]
  exact integral_add_compl measurableSet_Ioi hg

lemma density_fold (l : ℝ) : f l = fun x =>
    (2 * √2 / (l * √π)) * (shiftedMoment (l / 2) x + shiftedMoment (l / 2) (-x)) := by
  funext x
  have hp : -2 * (x - l / 2) ^ 2 = (-(1 / 2) * l ^ 2 + (2 * l * x)) + -2 * x ^ 2 := by ring
  have hm : -2 * (-x - l / 2) ^ 2 = (-(1 / 2) * l ^ 2 + -(2 * l * x)) + -2 * x ^ 2 := by ring
  rw [f, sinh_eq, shiftedMoment, shiftedMoment, hp, hm]
  simp only [exp_add]
  ring

end OMA.S_mo_125500

open OMA.S_mo_125500

theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hs : 0 ≤ sinh (2 * l * x) := by
      rw [sinh_eq]
      have ht : 0 ≤ 2 * l * x := by positivity
      exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)
    unfold f
    positivity
  · rw [density_fold]
    have hg := shiftedMoment_integrable (l / 2)
    exact ((hg.add (reflected_integrable _ hg)).const_mul _).integrableOn
  · rw [density_fold, integral_const_mul, folded_integral _ (shiftedMoment_integrable _),
      shiftedMoment_integral, Real.sqrt_div Real.pi_pos.le]
    field_simp [hl.ne', (Real.sqrt_pos.2 Real.pi_pos).ne',
      (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
