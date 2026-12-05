import OMAStatements.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  have ht : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨Real.sqrt (1 / 2), by linarith only [ht], ?_⟩
  intro x y hxy
  nlinarith only [ht, hxy, sq_nonneg (x - y)]
