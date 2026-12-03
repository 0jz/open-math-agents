import OMAStatements.S_mo_275026

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  constructor
  · intro u _ _
    rw [integral_id]
    nlinarith [sq_nonneg (3 * u - 1)]
  · norm_num [integral_id]
