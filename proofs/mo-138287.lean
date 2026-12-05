import OMAStatements.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u <;> cases v <;> cases w <;> try contradiction
  · change b + a + b ≤ max (2 * a + b) (a + 2 * b)
    calc
      b + a + b = a + 2 * b := by ring
      _ ≤ max (2 * a + b) (a + 2 * b) := le_max_right _ _
  · change a + b + a ≤ max (2 * a + b) (a + 2 * b)
    calc
      a + b + a = 2 * a + b := by ring
      _ ≤ max (2 * a + b) (a + 2 * b) := le_max_left _ _
