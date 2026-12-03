import OMAStatements.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  have hleft : 0 ≤ n ^ 2 / 2 := by positivity
  have hright : 0 ≤ C * Real.sqrt (n ^ 3) := mul_nonneg hC (Real.sqrt_nonneg _)
  have hsq := (sq_le_sq₀ hleft hright).2 h
  apply (mul_le_mul_iff_right₀ hn3).1
  calc
    n ^ 3 * n = 4 * (n ^ 2 / 2) ^ 2 := by ring
    _ ≤ 4 * (C * Real.sqrt (n ^ 3)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = n ^ 3 * (4 * C ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hn3.le]
      ring
