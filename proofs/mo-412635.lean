import OMAStatements.S_mo_412635

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  constructor
  · intro x y
    refine ⟨fun t => x + (y - x) * t, by simp, by simp [add_comm x], ?_⟩
    intro t
    exact (hasDerivAt_const_mul (x := t) (y - x)).const_add x
  · intro ρ hρ x
    exact is_const_of_deriv_eq_zero (f := fun t => ρ t x)
      (fun t => (hρ x t).differentiableAt) (fun t => (hρ x t).deriv) 1 0
