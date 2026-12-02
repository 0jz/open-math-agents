import OMAStatements.S_mse_320244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_320244.main := by
  intro x y h
  have h2 : (x - y) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h)
  have h4 : 0 < (x - y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h2)
  nlinarith
