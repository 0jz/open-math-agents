import OMAStatements.S_mo_279520

open Polynomial OMA.S_mo_279520 in
theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [P₁, P₂, derivative_sub, derivative_add, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, map_natCast]
    ring
  · simp only [P₂, P₃, derivative_sub, derivative_add, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, map_natCast]
    ring
  · simp only [P₃, P₄, derivative_sub, derivative_add, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, map_natCast]
    ring
  · intro h
    have := congrArg (eval 0) h
    simp [P₁, P₂, derivative_X_pow] at this
