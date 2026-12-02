import OMAStatements.S_mo_173281
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173281.main := by
  refine ⟨?_, ?_⟩
  · intro G _ u v
    simp only [OMA.S_mo_173281.solves, MulAut.conj_apply]
    group
  · refine ⟨MulAut.conj (FreeGroup.of true), MulAut.conj (FreeGroup.of true),
      FreeGroup.of true, FreeGroup.of false, FreeGroup.of true * FreeGroup.of false,
      Commute.refl _, ?_, ?_⟩
    · simp only [OMA.S_mo_173281.solves, MulAut.conj_apply]
      group
    · intro h
      have := h.eq
      revert this
      decide
