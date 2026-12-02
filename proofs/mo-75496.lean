import OMAStatements.S_mo_75496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_75496.main :=
  fun _a _b _p _q ha hb hpq => Real.young_inequality_of_nonneg ha hb hpq
