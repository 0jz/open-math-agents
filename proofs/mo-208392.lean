import OMAStatements.S_mo_208392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208392.main := by
  intro n A
  have hs : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  exact ⟨Matrix.det_eq_prod_roots_charpoly_of_splits hs,
    Matrix.trace_eq_sum_roots_charpoly_of_splits hs⟩
