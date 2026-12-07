import OMAReductions.R_oeis_a143935_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a143935_R1_H1_R1.H2 := by
  show Real.log 127 / Real.log 16 ≤ (3089 : ℝ) / 1768
  have h16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ h16 (by norm_num)]
  have hN : (127 : ℕ) ^ 1768 ≤ 16 ^ 3089 := by
    rw [show (127 : ℕ) ^ 1768 = (127 ^ 8) ^ 221 by rw [← pow_mul],
      show (16 : ℕ) ^ 3089 = (16 ^ 16) ^ 193 * 16 by rw [← pow_mul, ← pow_succ]]
    norm_num
  have hn : ((127 : ℝ) ^ 1768) ≤ (16 : ℝ) ^ 3089 := by exact_mod_cast hN
  have := Real.log_le_log (by positivity) hn
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith
