import OMAStatements.S_mo_407264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  have key : ∀ z : ℂ, OMA.S_mo_407264.objective h (-l) z = OMA.S_mo_407264.objective h l (-z) := by
    intro z
    unfold OMA.S_mo_407264.objective
    have e1 : z ^ 2 + Complex.I * ((-l : ℝ) : ℂ) * z = (-z) ^ 2 + Complex.I * (l : ℂ) * (-z) := by
      push_cast; ring
    have e2 : z ^ 2 - Complex.I * ((-l : ℝ) : ℂ) * z = (-z) ^ 2 - Complex.I * (l : ℂ) * (-z) := by
      push_cast; ring
    rw [e1, e2]
  ext y
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨-z, (key z).symm⟩
  · rintro ⟨z, rfl⟩; exact ⟨-z, by rw [key, neg_neg]⟩
