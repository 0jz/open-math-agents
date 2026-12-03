import OMAStatements.S_mo_203850
import Mathlib

open OMA.S_mo_203850

theorem OMA.solution : type_of% @OMA.S_mo_203850.main := by
  norm_num [OMA.S_mo_203850.coeffs]
  exact Eq.symm (Nat.eq_of_beq_eq_true rfl)
