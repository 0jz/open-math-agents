import OMAStatements.S_mo_437164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437164.main := by
  intro n f
  obtain ⟨N, hN, S, hS, h1, h2, h3⟩ := Module.End.exists_isNilpotent_isSemisimple (f := f)
  exact ⟨N, hN, S, hS, h1, h2, h3⟩
