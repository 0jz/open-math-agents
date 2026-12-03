import OMAStatements.S_mo_450112
import Mathlib

open Polynomial OMA.S_mo_450112

theorem OMA.solution : type_of% @OMA.S_mo_450112.main := by
  let v : ℚ[X] := 1 - 5 * X^4
  let u : ℚ[X] := X^4 * v
  refine ⟨-25 + v^2 * (-10 + 10*u - 5*u^2 + u^3), ?_⟩
  unfold approximation u v
  ring
