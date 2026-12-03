import OMAStatements.S_mo_204275
import Mathlib

open OMA S_mo_204275

theorem OMA.solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  let D : ℝ := 1 + s ^ 2 + t ^ 2
  have hD : D ≠ 0 := by
    dsimp [D]
    nlinarith [sq_nonneg s, sq_nonneg t]
  have hD' : 1 + (1 - s ^ 2 - t ^ 2) / D ≠ 0 := by
    dsimp [D]
    intro h
    field_simp at h
    nlinarith [sq_nonneg s, sq_nonneg t]
  constructor
  · dsimp [u, v, w, D]
    field_simp
    ring
  constructor
  · dsimp [u, w, D]
    field_simp
    ring
  · dsimp [v, w, D]
    field_simp
    ring
