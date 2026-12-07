import OMAReductions.R_oeis_a143935_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a143935_R1_H1_R1.H1 := by
  show (4941 : ℝ) / 2828 ≤ Real.log 127 / Real.log 16
  have h16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ (by norm_num) h16]
  have keyN0 : ((16 : ℕ) ^ 243) ^ 20 * 16 ^ 81 ≤ ((127 : ℕ) ^ 202) ^ 14 := by decide
  have keyN : (16 : ℕ) ^ 4941 ≤ 127 ^ 2828 := by
    rw [← pow_mul, ← pow_mul, ← pow_add] at keyN0
    exact keyN0
  have key : ((16 : ℝ) ^ 4941) ≤ (127 : ℝ) ^ 2828 := by exact_mod_cast keyN
  have := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith
