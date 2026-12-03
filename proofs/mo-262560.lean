import OMAStatements.S_mo_262560

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have hA0 : A ≠ 0 := by
    intro h
    simp [h] at hA
  have hzn : ‖B / A‖ = 1 := by
    rw [norm_div, hA, hB]
    norm_num
  have hexp : Complex.exp ((Complex.arg (B / A) : ℝ) * Complex.I) = B / A := by
    have := Complex.norm_mul_exp_arg_mul_I (B / A)
    rw [hzn] at this
    simpa using this
  refine ⟨fun t => A * Complex.exp (((t * Complex.arg (B / A) : ℝ) : ℂ) * Complex.I), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simp
  · simp only [one_mul]
    rw [hexp]
    field_simp
  · intro t
    rw [norm_mul, hA, Complex.norm_exp_ofReal_mul_I]
    norm_num
