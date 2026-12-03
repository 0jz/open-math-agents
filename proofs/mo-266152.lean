import OMAStatements.S_mo_266152

theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have ha_diag : a < Real.sqrt (a ^ 2 + b ^ 2) :=
    (Real.lt_sqrt ha.le).2 (lt_add_of_pos_right _ (pow_pos hb 2))
  have hb_diag : b < Real.sqrt (a ^ 2 + b ^ 2) :=
    (Real.lt_sqrt hb.le).2 (lt_add_of_pos_left _ (pow_pos ha 2))
  constructor
  · linarith only [hb_diag]
  · linarith only [ha_diag]
