import OMAStatements.S_mo_122616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_122616.main := by
  intro a b
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  exact Nat.gcd_eq_gcd_ab a b
