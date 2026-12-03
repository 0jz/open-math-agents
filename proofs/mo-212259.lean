import OMAStatements.S_mo_212259

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  constructor
  · intro x y hxy
    field_simp [sub_ne_zero.mpr hxy]
    ring
  · have h : (fun t : ℝ => t + (1 - t)) = fun _ => 1 := by
      funext t
      ring
    simp only [h, intervalIntegral.integral_const, sub_zero, one_smul]
