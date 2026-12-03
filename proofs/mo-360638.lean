import OMAStatements.S_mo_360638

open OMA.S_mo_360638

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha_lt_one
  have step_bound (y : ℝ) : |step a y| ≤ a * |y| := by
    unfold step
    split
    · simpa only [abs_zero] using mul_nonneg ha.le (abs_nonneg y)
    · simp only [abs_mul, abs_of_pos ha, le_refl]
  have orbit_bound (n : ℕ) : |orbit a x n| ≤ a ^ n * |x| := by
    induction n with
    | zero => simp only [orbit, pow_zero, one_mul, le_refl]
    | succ n ih =>
      rw [orbit, pow_succ', mul_assoc]
      exact (step_bound (orbit a x n)).trans (mul_le_mul_of_nonneg_left ih ha.le)
  refine ⟨orbit_bound, ?_⟩
  have bound_tendsto : Filter.Tendsto (fun n : ℕ => a ^ n * |x|) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha_lt_one).mul_const (|x|)
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero (fun n => abs_nonneg (orbit a x n)) orbit_bound bound_tendsto)
