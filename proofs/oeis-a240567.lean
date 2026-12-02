import OMAStatements.S_oeis_a240567

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a240567.main := by
  intro n h
  unfold OMA.S_oeis_a240567.a
  rw [if_neg (by omega)]
