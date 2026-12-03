import OMAStatements.S_mo_235586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by
  intro a b
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 1 0 ⟨1, by norm_num⟩
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    refine ⟨k * n, ?_⟩
    rw [Int.cast_mul, ← hn]
    ring
