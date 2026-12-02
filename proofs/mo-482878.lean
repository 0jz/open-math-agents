import OMAStatements.S_mo_482878
import Mathlib

open OMA.S_mo_482878 in
theorem OMA.solution : type_of% @OMA.S_mo_482878.main := by
  intro n hn k hk
  simp only [Finset.mem_Icc] at hn hk
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨hk1, hk2⟩ := hk
  interval_cases n <;> interval_cases k <;>
    decide +kernel

