import OMAStatements.S_mo_3699
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · have hc : Real.cos (θ - φ) ≤ 1 := Real.cos_le_one (θ - φ)
    have hid : Real.cos (θ - φ) = Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ := by
      rw [Real.cos_sub]
    have hmul : Real.cos θ * (Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)) ≤ 1 := by
      field_simp
      linarith
    have hpos : 0 < Real.cos θ := hθ
    field_simp
    linarith
  · intro hφ
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq φ]
