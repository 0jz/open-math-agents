import OMAStatements.S_mo_459869

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  constructor
  · intro u v _ _ huv
    rw [div_le_iff₀ huv, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    constructor <;> intro h <;> linarith
  · constructor
    · rw [intervalIntegral.integral_div, integral_id]
      norm_num
    · norm_num
