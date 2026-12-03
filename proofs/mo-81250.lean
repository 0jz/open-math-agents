import OMAStatements.S_mo_81250

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  constructor
  · intro i
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · intro f hf
    apply Finset.sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    rcases hf i with ⟨hf0, hf1⟩
    by_cases ha0 : a i ≤ 0
    · rw [max_eq_left ha0, min_eq_right zero_le_one]
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (sub_nonneg.mpr ha0),
        abs_of_nonneg (sub_nonneg.mpr (ha0.trans hf0))]
      exact sub_le_sub_right hf0 _
    · rw [max_eq_right (le_of_not_ge ha0)]
      by_cases ha1 : a i ≤ 1
      · simpa [min_eq_right ha1] using (sq_nonneg (f i - a i))
      · have ha1' : 1 ≤ a i := le_of_not_ge ha1
        rw [min_eq_left ha1']
        apply sq_le_sq.mpr
        rw [abs_of_nonpos (sub_nonpos.mpr ha1'),
          abs_of_nonpos (sub_nonpos.mpr (hf1.trans ha1'))]
        exact neg_le_neg (sub_le_sub_right hf1 _)
