import OMAStatements.S_mo_239166
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  have h : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [h]
  norm_num [Finset.sum_range_succ, Finset.sum_insert, Nat.reduceSucc] <;> ring
