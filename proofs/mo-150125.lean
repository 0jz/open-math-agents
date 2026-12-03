import OMAStatements.S_mo_150125

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨contDiff_const_smul (2 : ℝ), contDiff_const_smul (1 / 2 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  · intro x
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  · intro x
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  · intro x
    exact O.map_smul (2 : ℝ) x
