import OMAStatements.S_mo_195304

open OMA.S_mo_195304 MeasureTheory

lemma oma195304_freq_zero : frequency 0 = Real.pi / 2 := by
  norm_num [frequency]

lemma oma195304_right (x t s : ℝ) : G x 1 t s = 0 := by
  have hc (n : ℕ) : Real.cos (frequency n) = 0 := by
    rw [show frequency n = Real.pi / 2 + (n : ℝ) * Real.pi by unfold frequency; ring]
    simp [Real.cos_add, Real.cos_pi_div_two]
  by_cases h : s < t <;> simp [G, h, hc]

lemma oma195304_scaled_cos (c : ℝ) (hc : c ≠ 0) :
    (∫ y in (0 : ℝ)..1, Real.cos (c * y)) = Real.sin c / c := by
  apply (eq_div_iff hc).2
  rw [mul_comm]
  simpa only [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero] using
    (intervalIntegral.mul_integral_comp_mul_left (f := Real.cos) (a := 0) (b := 1) c)

lemma oma195304_cos_nat (n : ℕ) (hn : n ≠ 0) :
    (∫ y in (0 : ℝ)..1, Real.cos (((n : ℝ) * Real.pi) * y)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [oma195304_scaled_cos _ (mul_ne_zero hn' Real.pi_ne_zero), Real.sin_nat_mul_pi, zero_div]

lemma oma195304_orth (n : ℕ) :
    (∫ y in (0 : ℝ)..1, Real.cos (frequency n * y) * Real.cos (frequency 0 * y)) =
      if n = 0 then 1 / 2 else 0 := by
  have hplus : frequency n + frequency 0 = ((n + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast
    unfold frequency
    push_cast
    ring
  have hminus : frequency n - frequency 0 = (n : ℝ) * Real.pi := by
    unfold frequency
    push_cast
    ring
  have hprod (y : ℝ) : Real.cos (frequency n * y) * Real.cos (frequency 0 * y) =
      (1 / 2) * (Real.cos (((n : ℝ) * Real.pi) * y) +
        Real.cos ((((n + 1 : ℕ) : ℝ) * Real.pi) * y)) := by
    rw [← hminus, ← hplus, sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  have hi (m : ℕ) : IntervalIntegrable (fun y : ℝ => Real.cos (((m : ℝ) * Real.pi) * y)) volume 0 1 :=
    (show Continuous (fun y : ℝ => Real.cos (((m : ℝ) * Real.pi) * y)) by fun_prop).intervalIntegrable 0 1
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi n) (hi (n + 1)),
    oma195304_cos_nat (n + 1) (by omega), add_zero]
  by_cases hn : n = 0
  · subst n
    norm_num [intervalIntegral.integral_const]
  · rw [oma195304_cos_nat n hn, if_neg hn, mul_zero]

lemma oma195304_initial (x t : ℝ) (ht : 0 < t) :
    Continuous (fun y : ℝ => G x y t 0 * Real.cos (frequency 0 * y)) ∧
    (∫ y in (0 : ℝ)..1, G x y t 0 * Real.cos (frequency 0 * y)) =
      Real.cos (frequency 0 * x) * Real.exp (-(frequency 0 ^ 2) * t) := by
  let f : ℕ → ContinuousMap ℝ ℝ := fun n =>
    ⟨fun y => (2 * Real.cos (frequency n * x) * Real.exp (-(frequency n ^ 2) * t)) *
      (Real.cos (frequency n * y) * Real.cos (frequency 0 * y)), by fun_prop⟩
  let v : ℕ → ℝ := fun n => 2 * Real.exp ((n : ℝ) * -t)
  have hv : Summable v := (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ht)).mul_left 2
  have hbound (n : ℕ) (y : ℝ) : ‖f n y‖ ≤ v n := by
    have hp : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hfreq : (n : ℝ) + 1 ≤ frequency n := by
      unfold frequency
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hp)]
    have hsq : (n : ℝ) ≤ frequency n ^ 2 := by
      nlinarith [sq_nonneg (frequency n - 1), Nat.cast_nonneg (α := ℝ) n]
    have he : Real.exp (-(frequency n ^ 2) * t) ≤ Real.exp ((n : ℝ) * -t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hsq) ht.le]
    change ‖(2 * Real.cos (frequency n * x) * Real.exp (-(frequency n ^ 2) * t)) *
      (Real.cos (frequency n * y) * Real.cos (frequency 0 * y))‖ ≤ v n
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * 1 * Real.exp ((n : ℝ) * -t)) * (1 * 1) := by
        gcongr <;> exact Real.abs_cos_le_one _
      _ = v n := by simp [v]
  have hfun : (fun y : ℝ => G x y t 0 * Real.cos (frequency 0 * y)) = fun y => ∑' n, f n y := by
    funext y
    rw [G, if_pos ht, sub_zero, ← tsum_mul_left, ← tsum_mul_right]
    apply tsum_congr
    intro n
    dsimp [f]
    ring
  rw [hfun]
  refine ⟨continuous_tsum (fun n => (f n).continuous) hv hbound, ?_⟩
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 1, isCompact_uIcc⟩
  have hf : Summable fun n => ‖(f n).restrict (K : Set ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hv
    exact ((f n).restrict (K : Set ℝ) |>.norm_le (by dsimp [v]; positivity)).2 (fun y => hbound n y)
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (f := f) hf]
  have hterm (n : ℕ) : (∫ y in (0 : ℝ)..1, f n y) =
      (2 * Real.cos (frequency n * x) * Real.exp (-(frequency n ^ 2) * t)) *
        (if n = 0 then 1 / 2 else 0) := by
    change (∫ y in (0 : ℝ)..1, (2 * Real.cos (frequency n * x) *
      Real.exp (-(frequency n ^ 2) * t)) * (Real.cos (frequency n * y) *
      Real.cos (frequency 0 * y))) = _
    rw [intervalIntegral.integral_const_mul, oma195304_orth]
  rw [tsum_eq_single 0]
  · rw [hterm, if_pos rfl]
    ring
  · intro n hn
    rw [hterm, if_neg hn, mul_zero]

lemma oma195304_integral_pos (t : ℝ) :
    0 < (∫ y in (0 : ℝ)..1, Real.cos (frequency 0 * y) * Real.exp (-(frequency 0 ^ 2) * t)) := by
  rw [intervalIntegral.integral_mul_const, oma195304_freq_zero,
    oma195304_scaled_cos _ (by positivity), Real.sin_pi_div_two]
  positivity

theorem OMA.solution : type_of% @OMA.S_mo_195304.main := by
  let u₀ : ℝ → ℝ := fun x => Real.cos (frequency 0 * x)
  let u : ℝ → ℝ → ℝ := fun x t => u₀ x * Real.exp (-(frequency 0 ^ 2) * t)
  refine ⟨0, fun _ => 0, fun _ => 0, fun _ => 1, u₀, u,
    contDiff_const.contDiffOn, contDiff_const.contDiffOn, contDiff_const.contDiffOn, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x hx
      simp [u]
    · intro x hx t ht
      have hi := oma195304_initial x t ht
      have hc : Continuous (fun y : ℝ => u y t) := by dsimp [u, u₀]; fun_prop
      simp only [mul_zero, zero_mul, add_zero, sub_zero, derivWithin_fun_const, Pi.zero_apply,
        intervalIntegral.integral_zero, one_mul, oma195304_right]
      exact ⟨hi.1.intervalIntegrable 0 1, fun _ _ => ⟨intervalIntegrable_const, intervalIntegrable_const⟩,
        hc.intervalIntegrable 0 1, intervalIntegrable_const, intervalIntegrable_const,
        intervalIntegrable_const, intervalIntegrable_const, hi.2.symm⟩
  · intro h
    have hb := (h.2 1 zero_lt_one).2.2.2.2
    have hz : u 1 1 = 0 := by simp [u, u₀, oma195304_freq_zero, Real.cos_pi_div_two]
    simp only [one_mul, hz] at hb
    exact (ne_of_gt (oma195304_integral_pos 1)) hb.symm
