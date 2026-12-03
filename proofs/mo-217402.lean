import OMAStatements.S_mo_217402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn he
  obtain ⟨a, b, h⟩ := hq.mul_left hn
  rw [he] at h
  apply isUnit_of_dvd_one
  exact ⟨a * m + b, by rw [← h]; ring⟩
