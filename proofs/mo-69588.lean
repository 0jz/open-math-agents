import OMAStatements.S_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hprod : 0 ≤ J * Real.arctan x :=
        mul_nonneg_of_nonpos_of_nonpos hJ (Real.arctan_le_zero.mpr hx.le)
      exact ((ne_of_gt (add_pos_of_pos_of_nonneg (neg_pos.mpr hx) hprod)) h).elim
    · exact hx
    · have hprod : J * Real.arctan x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hJ (Real.arctan_nonneg.mpr hx.le)
      exact ((ne_of_lt (add_neg_of_neg_of_nonpos (neg_neg_of_pos hx) hprod)) h).elim
  · rintro rfl
    simp
