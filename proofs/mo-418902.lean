import OMAStatements.S_mo_418902

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro G V _ _ _ _ rho
  constructor
  · intro h W _ hInvariant
    exact h W hInvariant
  · intro h W hInvariant
    exact h W (W.closed_of_finiteDimensional) hInvariant
