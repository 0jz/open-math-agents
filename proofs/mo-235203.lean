import OMAStatements.S_mo_235203
import Mathlib

open Complex

 theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  constructor
  · intro a
    rw [isUnit_iff_ne_zero]
    intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
  · intro z
    constructor
    · intro h
      by_contra hz
      have hne : (-z : ℂ) ≠ 0 := by
        intro hn
        apply hz
        simpa using hn
      have hu : IsUnit (-z : ℂ) := (isUnit_iff_ne_zero).2 hne
      have hzero := h 1 (-z) hu
      simpa using hzero
    · intro hz
      subst z
      simp
