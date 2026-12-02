import OMAStatements.S_mo_199245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    have h3 : (y - 2) * ((y + 1) * (y + 1)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · left; exact ⟨by linear_combination (y + 2) * h, by linear_combination h⟩
    · have : y + 1 = 0 := by simpa using h
      right; exact ⟨by linear_combination (y - 1) * this, by linear_combination this⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> norm_num

