import OMAStatements.S_mo_12775

theorem OMA.solution : type_of% @OMA.S_mo_12775.main := by
  intro n R inst A B C
  funext i j k
  unfold OMA.S_mo_12775.bhattacharyaMesnerProduct
  apply Finset.sum_congr rfl
  intro l _
  exact (mul_comm _ _).trans (mul_assoc _ _ _).symm
