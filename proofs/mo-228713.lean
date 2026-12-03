import OMAStatements.S_mo_228713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have h2 : f 2 = f 1 := h 1
  have h4 : f 4 = f 2 := h 2
  have h3 : f 3 = f 4 := h 4
  have cases₅ : ∀ y : ZMod 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  rcases cases₅ x with e | e | e | e | e <;> subst x <;> solve_by_elim [Eq.trans]
