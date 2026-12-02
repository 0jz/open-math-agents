import OMAStatements.S_mo_181767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_⟩
  · show ∀ v, OMA.S_mo_181767.cayley.degree v = 5
    decide +kernel
  · show ∀ v w : Fin 4 → ZMod 2, v ≠ w → ¬ OMA.S_mo_181767.cayley.Adj v w →
      Fintype.card (OMA.S_mo_181767.cayley.commonNeighbors v w) = 2
    decide +kernel
