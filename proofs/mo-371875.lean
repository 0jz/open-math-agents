import OMAStatements.S_mo_371875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := by
  intro X a b c h1 h2
  funext x
  have := congrFun h1 (c x)
  have h3 := congrFun h2 x
  simp only [Function.comp_apply] at *
  rw [← this, h3]
