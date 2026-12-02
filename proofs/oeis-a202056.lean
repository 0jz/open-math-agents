import OMAStatements.S_oeis_a202056

theorem OMA.solution : type_of% @OMA.S_oeis_a202056.main := by
  intro n h1 h8
  interval_cases n <;> decide
