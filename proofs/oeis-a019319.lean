import OMAStatements.S_oeis_a019319

theorem OMA.solution : type_of% @OMA.S_oeis_a019319.main := by
  refine ⟨12, fun n hn => ?_⟩
  have h1 : ¬ n < 12 := by omega
  simp [OMA.S_oeis_a019319.a, h1]
