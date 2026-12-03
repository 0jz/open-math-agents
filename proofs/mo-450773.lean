import OMAStatements.S_mo_450773

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c mulLeft mulRight
  constructor
  · intro x hx
    have hbx : b x ≠ 0 := fun h => hx (b.injective (h.trans b.map_zero.symm))
    exact a.bijective.comp ((mulLeft (b x) hbx).comp c.bijective)
  · intro y hy
    have hcy : c y ≠ 0 := fun h => hy (c.injective (h.trans c.map_zero.symm))
    exact a.bijective.comp ((mulRight (c y) hcy).comp b.bijective)
