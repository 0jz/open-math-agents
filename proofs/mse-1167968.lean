import OMAStatements.S_mse_1167968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1167968.main := by
  intro n h
  have h9 : ((n ^ 3 + 2 : ℤ) : ZMod 9) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (by exact_mod_cast h)
  push_cast at h9
  generalize (n : ZMod 9) = x at h9
  revert x h9
  decide
