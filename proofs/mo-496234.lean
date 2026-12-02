import OMAStatements.S_mo_496234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496234.main := by
  intro n m C f h
  exact h.ae_differentiableAt
