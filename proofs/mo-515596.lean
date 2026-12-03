import OMAStatements.S_mo_515596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515596.main := fun n =>
  ComputablePred.halting_problem n
