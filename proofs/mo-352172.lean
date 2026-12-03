import OMAStatements.S_mo_352172

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  have linearTime := (hasDerivAt_const_mul (x := t) (3 : ℝ)).mul_const x
  have linearSpace := hasDerivAt_const_mul (x := x) (3 * t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (hasDerivAt_const t (x ^ 3)).sub linearTime using 1 <;> first | rfl | ring
  · convert ((hasDerivAt_id' x).pow 3).sub linearSpace using 1 <;> first | rfl | ring
  · convert (((hasDerivAt_id' x).pow 2).const_mul (3 : ℝ)).sub
      (hasDerivAt_const x (3 * t)) using 1 <;> first | rfl | ring
  · ring
