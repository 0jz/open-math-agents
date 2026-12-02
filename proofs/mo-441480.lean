import OMAStatements.S_mo_441480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441480.main :=
  fun K _ _ => NumberField.Units.finrank_eq K
