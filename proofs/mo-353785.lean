import OMAStatements.S_mo_353785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353785.main := by
  intro f g
  exact ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
