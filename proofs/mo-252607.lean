import OMAStatements.S_mo_252607

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B h
  let E (i : Fin d) : Set Ω := {ω | t ≤ |X i ω|}
  have hUnion : {ω | ∃ i, t ≤ |X i ω|} = ⋃ i, E i := by
    ext ω
    simp [E]
  rw [hUnion]
  calc
    μ.real (⋃ i, E i) ≤ ∑ i, μ.real (E i) :=
      MeasureTheory.measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum (fun i _ => h i)
    _ = (d : ℝ) * B := by simp [nsmul_eq_mul]
