import OMAStatements.S_mo_447673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  constructor
  · intro h
    have h1 : Real.sqrt (x - a) = 0 := by
      rcases mul_eq_zero.mp h with h2 | h2
      · exact absurd h2 hk
      · exact h2
    have h3 : x - a ≤ 0 := Real.sqrt_eq_zero'.mp h1
    linarith
  · intro h
    subst h
    simp
