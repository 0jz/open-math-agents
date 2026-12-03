import OMAStatements.S_mo_455721
import Mathlib

open OMA.S_mo_455721

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  constructor
  · intro s hs
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · norm_num [mul, inverse]
    · norm_num [mul, inverse]
  constructor
  · norm_num [ballOne, generators, inverse]
  · norm_num [ballOne, generators, inverse]
