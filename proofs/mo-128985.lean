import OMAStatements.S_mo_128985

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X inst c hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact add_pos_of_nonneg_of_pos dist_nonneg hc
  · intro x y
    rw [dist_comm x y]
  · intro x y z
    linarith only [dist_triangle x y z, hc]
  · intro x
    rw [dist_self, zero_add]
