import OMAStatements.S_arxiv_2610_04944
import Mathlib

open Set Filter
open scoped Topology

noncomputable section

lemma f_cont : Continuous (fun u : ℝ => u ^ 2 * (u - 1) / (1 + u ^ 2)) := by
  apply Continuous.div₀ <;> first | fun_prop | (intro x; positivity)

lemma potential_deriv (t : ℝ) : HasDerivAt OMA.S_arxiv_2610_04944.potential
    (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t := by
  exact (intervalIntegral.integral_hasDerivAt_right
    (f_cont.intervalIntegrable 1 t) (f_cont.stronglyMeasurableAtFilter _ _) f_cont.continuousAt).const_mul 120

lemma potential_eq_deriv (t : ℝ) :
    deriv OMA.S_arxiv_2610_04944.potential t =
      120 * (t ^ 2 * (t - 1) / (1 + t ^ 2)) :=
  (potential_deriv t).deriv

lemma second_deriv (t : ℝ) : HasDerivAt (deriv OMA.S_arxiv_2610_04944.potential)
    (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
  rw [deriv_eq potential_deriv]
  apply HasDerivAt.const_mul
  have h := (hasDerivAt_id t).pow 2
  convert ((h.mul ((hasDerivAt_id t).sub (hasDerivAt_const t 1))).div
    ((hasDerivAt_const t 1).add h) (by change 1+t^2 ≠ 0; positivity)) using 1
  · rfl
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
    field_simp
    ring

lemma initial_bound : OMA.S_arxiv_2610_04944.potential 0 ≤ 10 := by
  unfold OMA.S_arxiv_2610_04944.potential
  rw [intervalIntegral.integral_symm 0 1]
  have hi : (∫ u : ℝ in (0:ℝ)..1, (u^3 - u^2)) ≤
      ∫ u : ℝ in (0:ℝ)..1, u ^ 2 * (u-1) / (1+u^2) := by
    apply intervalIntegral.integral_mono_on (by norm_num) _ (f_cont.intervalIntegrable _ _)
    · intro x hx
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x^2)) (sub_nonpos.mpr hx.2)]
    · exact (by fun_prop : Continuous (fun u : ℝ => u^3-u^2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub, integral_pow, integral_pow] at hi
  · norm_num at hi
    linarith
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  refine ⟨by simp [OMA.S_arxiv_2610_04944.potential], initial_bound, by norm_num [(potential_deriv 0).deriv], by norm_num [(potential_deriv 1).deriv], ?_⟩
  intro t
  refine ⟨?_, potential_deriv t, second_deriv t, ?_⟩
  · unfold OMA.S_arxiv_2610_04944.potential
    apply mul_nonneg (by norm_num)
    by_cases ht : 1 ≤ t
    · apply intervalIntegral.integral_nonneg ht
      intro u hu
      exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.1)) (by positivity)
    · rw [intervalIntegral.integral_symm t 1]
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg (le_of_not_ge ht)
      intro u hu
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hu.2)) (by positivity))
  · rw [(second_deriv t).deriv, abs_le]
    have hd : 0 < (1+t^2)^2 := by positivity
    have ha : (1-t^2+2*t)/(1+t^2)^2 ≤ 2 := by
      apply (div_le_iff₀ hd).2
      nlinarith [sq_nonneg (t-1), sq_nonneg (t^2), sq_nonneg t]
    have hb : -2 ≤ (1-t^2+2*t)/(1+t^2)^2 := by
      apply (le_div_iff₀ hd).2
      nlinarith [sq_nonneg (t+1), sq_nonneg (t^2), sq_nonneg t]
    constructor <;> linarith
