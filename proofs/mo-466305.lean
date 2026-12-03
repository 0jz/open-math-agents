import OMAStatements.S_mo_466305
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    have hc : x₁*y₁*y₂ + x₂*z₁*z₂ = w₁*w₂ := by
      simpa using h0
    have ha : x₁ + x₂ = 1 := by
      linear_combination (h1 + hm1 - 2*h0) / 2
    have hb : x₁*(y₁+y₂)+x₂*(z₁+z₂) = w₁+w₂ := by
      norm_cast at *
      grind
    exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩ t
    linear_combination (t^2)*ha - t*hb + hc
