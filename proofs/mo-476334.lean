import OMAStatements.S_mo_476334
import Mathlib

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply, if_neg (Nat.ne_of_gt hn)]
