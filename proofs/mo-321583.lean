import OMAStatements.S_mo_321583

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  refine ⟨?_, ?_⟩
  · intro hq
    have hq_pos : 0 < q := by linarith
    have hr : ‖q⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
      exact inv_lt_one_of_one_lt₀ hq
    have hsum : Summable (fun n : ℕ+ => (n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) :=
      (summable_norm_pow_mul_geometric_div_one_sub a hr).subtype _
    have heq : (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) =
        fun n : ℕ+ => -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := by
      ext n
      have hqn0 : q ^ (n : ℕ) ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hq1 : 1 - q ^ (n : ℕ) ≠ 0 := by
        have : 1 < q ^ (n : ℕ) := one_lt_pow₀ hq n.pos.ne'
        linarith
      have hqi1 : 1 - (q ^ (n : ℕ))⁻¹ ≠ 0 := by
        have : (q ^ (n : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq n.pos.ne')
        linarith
      rw [inv_pow, neg_div', div_eq_div_iff hq1 hqi1]
      have hmul : (q ^ (n : ℕ))⁻¹ * q ^ (n : ℕ) = 1 := inv_mul_cancel₀ hqn0
      calc
        (n : ℝ) ^ a * (1 - (q ^ (n : ℕ))⁻¹)
            = -(n : ℝ) ^ a * (q ^ (n : ℕ))⁻¹ + (n : ℝ) ^ a * ((q ^ (n : ℕ))⁻¹ * q ^ (n : ℕ)) := by
            rw [hmul, mul_one]; ring
        _ = -((n : ℝ) ^ a * (q ^ (n : ℕ))⁻¹) * (1 - q ^ (n : ℕ)) := by ring
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hsum.neg
    · rw [heq, tsum_neg, tsum_pow_div_one_sub_eq_tsum_sigma hr a]
  · intro hq0 hq1
    have hr : ‖q‖ < 1 := by
      rw [Real.norm_of_nonneg hq0.le]
      exact hq1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hsum
      have htend := Metric.tendsto_nhds.mp hsum.tendsto_cofinite_zero 1 one_pos
      obtain ⟨n, hn⟩ := htend.exists
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ a := by
        exact one_le_pow₀ (by exact_mod_cast n.pos)
      have hqn_lt : q ^ (n : ℕ) < 1 := pow_lt_one₀ hq0.le hq1 n.pos.ne'
      have hqn_pos : 0 < q ^ (n : ℕ) := pow_pos hq0 _
      have hden_pos : 0 < 1 - q ^ (n : ℕ) := sub_pos.mpr hqn_lt
      have hle : (1 : ℝ) ≤ (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) := by
        rw [le_div_iff₀ hden_pos]
        nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hn
      linarith
    · intro N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hqn_lt : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      have hden : 1 - q ^ n ≠ 0 := sub_ne_zero.mpr hqn_lt.ne'
      field_simp [hden]
      ring
    · exact (summable_norm_pow_mul_geometric_div_one_sub a hr).subtype _
    · exact tsum_pow_div_one_sub_eq_tsum_sigma hr a
