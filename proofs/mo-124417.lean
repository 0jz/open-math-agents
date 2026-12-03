import OMAStatements.S_mo_124417

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples (1 : ℚ), AddSubgroup.mem_zmultiples 1, ?_⟩
  intro h
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_one] at hz
  have hmul : (2 : ℚ) * (z : ℚ) = 1 := by
    rw [hz]
    norm_num
  have hzInt : (2 : ℤ) * z = 1 := by exact_mod_cast hmul
  omega
