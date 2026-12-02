import OMAStatements.S_mo_466205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range (Int.cast : ℤ → ℝ), ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have h : a ≠ b := fun h => hab (by rw [h])
    rw [← Int.cast_sub, ← Int.cast_abs]
    have : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr h)
    exact_mod_cast this
  · intro x
    refine ⟨(round x : ℝ), ⟨round x, rfl⟩, ?_⟩
    exact abs_sub_round x
