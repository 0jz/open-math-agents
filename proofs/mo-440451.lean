import OMAStatements.S_mo_440451
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  constructor
  · intro a b hab
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h : (1 : ℤ) ≤ |a - b| := Int.one_le_abs hne
    have hc : (1 : ℝ) ≤ ((|a - b| : ℤ) : ℝ) := by
      exact_mod_cast h
    have hc' : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      simpa [Int.cast_abs, Int.cast_sub] using hc
    linarith
  · intro a
    norm_num [Int.cast_add, Int.cast_one]
