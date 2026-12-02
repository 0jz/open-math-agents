import OMAStatements.S_mo_449465

open OMA.S_mo_449465

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  dsimp only
  refine ⟨⟨1, (2 : ℚ) • (1 : Mat), isUnit_one, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨⟨(2 : ℚ) • (1 : Mat), (1 / 2 : ℚ) • (1 : Mat), by ext i j; fin_cases i <;> fin_cases j <;> norm_num, by ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩, rfl⟩
  · simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mulT]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mulT]
  · rintro ⟨a, b, h⟩
    have h10 := congrArg (fun m : Mat => m 1 0) h
    unfold OMA.S_mo_449465.gauge at h10
    simp [mulT, Matrix.mul_apply, Fin.sum_univ_two] at h10
