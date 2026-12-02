import OMAStatements.S_oeis_a216714

theorem OMA.solution : type_of% @OMA.S_oeis_a216714.main := by
  intro n _
  have h : n + 3 - 5 = n - 2 := by omega
  simp [OMA.S_oeis_a216714.a038360, OMA.S_oeis_a216714.a216714, h]
