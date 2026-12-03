import OMAStatements.S_mo_321849

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  dsimp only
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hcoeff := congrArg (fun f : Polynomial ℂ => f.coeff 1) hp
    simp [Polynomial.coeff_X_pow_mul'] at hcoeff
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
