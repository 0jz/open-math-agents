import OMAStatements.S_mo_195585

open MeasureTheory Set Filter

namespace OMA.S_mo_195585

noncomputable def expQuot (t : ℝ) : ℝ → ℝ :=
  Function.update (fun x : ℝ => (Real.exp (t * x) - 1) / x) 0 t

lemma continuous_expQuot (t : ℝ) : Continuous (expQuot t) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hd : HasDerivAt (fun x : ℝ => Real.exp (t * x)) t 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul t).exp)
    simpa [expQuot] using hd.continuousAt_div
  · have he : Continuous (fun y : ℝ => Real.exp (t * y)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hc : ContinuousAt (fun y : ℝ => (Real.exp (t * y) - 1) / y) x :=
      (he.continuousAt.sub continuousAt_const).div continuousAt_id hx
    apply hc.congr
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [expQuot, Function.update_of_ne hy]

lemma exp_series (z : ℝ) : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

lemma hasSum_expQuot (t x : ℝ) (hx : x ≠ 0) :
    HasSum (fun n : ℕ => (t ^ (n + 1) / ((n + 1).factorial : ℝ)) * x ^ n) (expQuot t x) := by
  have hs : HasSum (fun n : ℕ => (t * x) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp (t * x) - 1) := by
    simpa using (hasSum_nat_add_iff' 1).2 (exp_series (t * x))
  rw [expQuot, Function.update_of_ne hx]
  have he : (fun n : ℕ => (t ^ (n + 1) / ((n + 1).factorial : ℝ)) * x ^ n) =
      (fun n : ℕ => ((t * x) ^ (n + 1) / ((n + 1).factorial : ℝ)) / x) := by
    funext n
    rw [mul_pow, pow_succ x]
    field_simp
  rw [he]
  exact hs.div_const x

lemma integral_expQuot (t v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    (∫ x in 0..v, expQuot t x) = H (t * v) := by
  let F : ℕ → ℝ → ℝ := fun n x => (t ^ (n + 1) / ((n + 1).factorial : ℝ)) * x ^ n
  let B : ℕ → ℝ := fun n => |t| ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hB : Summable B := (summable_nat_add_iff 1).2 (exp_series |t|).summable
  have h : HasSum (fun n => ∫ x in 0..v, F n x) (∫ x in 0..v, expQuot t x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => B n)
    · intro n
      exact (continuous_const.mul (continuous_id.pow n)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hv₀] at hx
      dsimp [F, B]
      have hn : 0 ≤ ((n + 1).factorial : ℝ) := by positivity
      rw [abs_mul, abs_div, abs_pow, abs_pow, abs_of_nonneg hn, abs_of_nonneg hx.1.le]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1.le (hx.2.trans hv₁))
    · exact Eventually.of_forall fun _ _ => hB
    · exact continuous_const.intervalIntegrable _ _
    · refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hv₀] at hx
      exact hasSum_expQuot t x hx.1.ne'
  rw [← h.tsum_eq, H]
  apply tsum_congr
  intro n
  change (∫ x in (0 : ℝ)..v, (t ^ (n + 1) / ((n + 1).factorial : ℝ)) * x ^ n) = _
  rw [intervalIntegral.integral_const_mul, integral_pow, mul_pow]
  simp only [Nat.cast_add, Nat.cast_one, zero_pow (Nat.succ_ne_zero n), sub_zero]
  rw [← div_div]
  ring

noncomputable def sumQuot (a t : ℝ) (x : ℝ) : ℝ := expQuot t x + a * expQuot (-t) x

lemma continuous_sumQuot (a t : ℝ) : Continuous (sumQuot a t) :=
  (continuous_expQuot t).add (continuous_const.mul (continuous_expQuot (-t)))

lemma integral_sumQuot (a t v : ℝ) (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    (∫ x in 0..v, sumQuot a t x) = H (t * v) + a * H (-(t * v)) := by
  unfold sumQuot
  have hc : Continuous (fun x => a * expQuot (-t) x) :=
    continuous_const.mul (continuous_expQuot (-t))
  rw [intervalIntegral.integral_add ((continuous_expQuot t).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_expQuot t v h₀ h₁, integral_expQuot (-t) v h₀ h₁, neg_mul]

lemma sumQuot_eq (a x : ℝ) (ha : 0 < a) (hx : x ≠ 0) :
    sumQuot a (Real.log a) x = (Real.rpow a x + Real.rpow a (1 - x) - (a + 1)) / x := by
  simp only [sumQuot, expQuot, Function.update_of_ne hx, Real.rpow_eq_pow, Real.rpow_def_of_pos ha]
  rw [show Real.log a * (1 - x) = Real.log a + -Real.log a * x by ring,
    Real.exp_add, Real.exp_log ha]
  ring

end OMA.S_mo_195585

open OMA.S_mo_195585

theorem OMA.solution : type_of% @OMA.S_mo_195585.main := by
  intro a δ ha hδ hδ₁
  dsimp only
  let f := sumQuot a (Real.log a)
  have hf : Continuous f := continuous_sumQuot _ _
  have hsplit : (∫ x in δ..1, ((Real.rpow a x - 1) * (Real.rpow a (1 - x) - 1)) / (x * (1 - x))) =
      ∫ x in δ..1, (-f x - f (1 - x)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hδ₁.le
    intro x hx
    have h₀ : x ≠ 0 := (hδ.trans hx.1).ne'
    have h₁ : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    dsimp only [f]
    rw [sumQuot_eq a x ha h₀, sumQuot_eq a (1 - x) ha h₁,
      show (1 - (1 - x) : ℝ) = x by ring]
    have hp : Real.rpow a x * Real.rpow a (1 - x) = a := by
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_add ha, show x + (1 - x) = 1 by ring, Real.rpow_one]
    field_simp
    linear_combination hp
  have hf₁ : Continuous (fun x => -f x) := hf.neg
  have hf₂ : Continuous (fun x => f (1 - x)) := hf.comp (continuous_const.sub continuous_id)
  rw [hsplit, intervalIntegral.integral_sub (hf₁.intervalIntegrable (μ := volume) δ 1)
    (hf₂.intervalIntegrable (μ := volume) δ 1), intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left f 1, sub_self]
  have haux := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 δ) (hf.intervalIntegrable (μ := volume) δ 1)
  have h (v : ℝ) (h₀ : 0 ≤ v) (h₁ : v ≤ 1) := integral_sumQuot a (Real.log a) v h₀ h₁
  have hI : (∫ x in δ..1, f x) = (∫ x in 0..1, f x) - (∫ x in 0..δ, f x) := by linarith
  rw [hI]
  change -((∫ x in (0 : ℝ)..1, sumQuot a (Real.log a) x) -
    (∫ x in (0 : ℝ)..δ, sumQuot a (Real.log a) x)) -
    (∫ x in (0 : ℝ)..1 - δ, sumQuot a (Real.log a) x) = _
  rw [h 1 zero_le_one le_rfl, h δ hδ.le hδ₁.le, h (1 - δ) (by linarith) (by linarith)]
  ring
