import OMAStatements.S_mo_235369
import Mathlib

open OMA.S_mo_235369

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y h
  have hd : y - x ≠ 0 := sub_ne_zero.mpr h.symm
  induction n with
  | zero =>
    simp [H]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    simp only [H.eq_3] at *
    simp only [Nat.cast_succ] at *
    field_simp
    ring
