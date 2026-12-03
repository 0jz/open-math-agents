import OMAStatements.S_mo_215919
import Mathlib

open Nat

theorem OMA.solution : type_of% @OMA.S_mo_215919.main := by
  constructor
  · norm_num
  · intro a ha
    interval_cases a <;> norm_num [Nat.factorial]
