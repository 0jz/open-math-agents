import OMAStatements.S_mo_208743

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  simpa only [neg_one_mul, div_one] using (integral_gaussian_Ioi (1 : ℝ))
