import OMAStatements.S_mo_403147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403147.main := by
  intro p hp a ha
  haveI := Fact.mk hp
  exact ZMod.euler_criterion p ha
