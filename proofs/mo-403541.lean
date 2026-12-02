import OMAStatements.S_mo_403541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨rfl, ?_, ?_⟩
  · intro u v hu hv
    unfold OMA.S_mo_403541.evenWord at *
    simp [List.length_append]; omega
  · refine ⟨[()], [(), ()], [()], by simp, rfl, rfl, by simp [OMA.S_mo_403541.evenWord]⟩

