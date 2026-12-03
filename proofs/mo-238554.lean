import OMAStatements.S_mo_238554
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := (m : ℝ)) (by positivity) (by positivity)
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at h
  simpa [Nat.cast_succ, ← Real.exp_nat_mul, div_eq_mul_inv, mul_comm] using h
