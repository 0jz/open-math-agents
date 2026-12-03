import OMAStatements.S_mo_413968

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  dsimp only
  constructor
  · exact (differentiable_const (Real.exp (-c / 2) : ℂ)).mul hφ
  · intro z
    have hscale : Real.exp c * Real.exp (-c / 2) ^ 2 = 1 := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      rw [show c + (-c / 2 + -c / 2) = 0 by ring, Real.exp_zero]
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← mul_assoc, hscale, one_mul]
