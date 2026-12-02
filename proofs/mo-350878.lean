import OMAStatements.S_mo_350878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  have hl := (h ℂ (0 : ℂ →L[ℂ] ℂ)).mpr (by
    intro z v hv hz
    rw [map_zero, add_zero, ContinuousLinearMap.zero_apply] at hz
    have hz0 : z = 0 := by
      rcases smul_eq_zero.mp hz.symm with h | h
      · exact h
      · exact absurd h hv
    simp [hz0])
  have h1 := hl 1 one_pos
  rw [map_zero, smul_zero, NormedSpace.exp_zero, mul_one, norm_one] at h1
  exact lt_irrefl _ h1
