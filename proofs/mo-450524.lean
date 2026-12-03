import OMAStatements.S_mo_450524

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_450524.main := by
  intro Ω _ μ _ Z ell t x y
  simp only [add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos _), integral_const, probReal_univ, one_smul]
