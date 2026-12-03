import OMAStatements.S_mo_239959
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239959.main := by
  norm_num [OMA.S_mo_239959.units, OMA.S_mo_239959.cube, OMA.S_mo_239959.imageCube]
  refine (fun {n} ↦ Nat.six_eq_digitChar.mp) ?_
  rfl
