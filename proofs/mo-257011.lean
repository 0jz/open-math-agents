import OMAStatements.S_mo_257011
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257011.main := by
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  decide
