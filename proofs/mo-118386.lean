import OMAStatements.S_mo_118386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118386.main := by
  refine ⟨?_, by norm_num, ⟨3738971, by norm_num, ?_⟩, ⟨2561821, by norm_num, ?_⟩⟩ <;>
    simp [OMA.S_mo_118386.S, Finset.sum_range_succ, Nat.choose]
