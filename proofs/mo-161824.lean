import OMAStatements.S_mo_161824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA hn
  have h := Matrix.IsHadamard.four_dvd_card hA (by simpa using hn)
  simpa using h
