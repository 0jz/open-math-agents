import OMAStatements.S_mo_397061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397061.main := by
  intro f hf a b hab h
  exact exists_deriv_eq_zero hab hf.continuous.continuousOn h
