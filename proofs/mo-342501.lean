import OMAStatements.S_mo_342501

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨u, hu⟩ := hf 1
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  refine ⟨g, ?_, g.uniformContinuous⟩
  intro t
  change f (t • u) = t
  rw [f.map_smul, hu, smul_eq_mul, mul_one]
