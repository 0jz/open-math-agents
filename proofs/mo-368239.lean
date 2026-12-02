import OMAStatements.S_mo_368239
import Mathlib
open Polynomial OMA.S_mo_368239

theorem OMA.solution : type_of% @OMA.S_mo_368239.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    constructor <;> grind
  · intro a b x hab h0 h1 h2
    have hax : a*x = 0 := by
      linear_combination (-2/3)*(-h0 + ((1+6*x^2)/6)*h2 + (2*x/3)*h1 - (4*x^2/3)*h2)
    rcases hab with ha | hb
    · have hx : x = 0 := (mul_eq_zero.mp hax).resolve_left ha
      have : a = 0 := by
        rw [hx] at h1
        linear_combination h1 / 6
      exact ha this
    · exact hb (by linear_combination h2/6 - hax/2)
  · intro x y hx hy
    have h : (3 : AlgebraicClosure (ZMod 3)) = 0 := CharP.cast_eq_zero _ 3
    have h' : (6 : AlgebraicClosure (ZMod 3)) = 0 := by linear_combination 2*h
    simp_all
  · have h : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
    have h' : (6 : (ZMod 3)[X]) = 0 := by linear_combination 2*h
    simp [h', derivative_pow, h]
    decide
