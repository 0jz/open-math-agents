import OMAStatements.S_mo_162901
import Mathlib

-- Credit: @Oceanswave

/-!
For any metric `d`, evaluating the triangle inequality defect at `(x, y, x)` gives
`defect d x y x = d x y + d y x - d x x = 2 * d x y`. The relatedness inequalities at `(x, y, x)`
therefore yield `α * d₀ x y ≤ d x y ≤ β * d₀ x y`. Because both defects are nonnegative by the
triangle inequality and `α > 0`, the same bounds imply `defect d x y z = 0 ↔ defect d₀ x y z = 0`.
-/

open OMA.S_mo_162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  rintro X d d₀ α β ⟨hd0, hdsym, hdtri⟩ ⟨hd₀0, hd₀sym, hd₀tri⟩ ⟨hα, _, hrel⟩
  constructor
  · intro x y
    have h := hrel x y x
    have h1 : defect d x y x = 2 * d x y := by
      simp only [defect, (hd0 x x).mpr rfl, hdsym y x]; ring
    have h2 : defect d₀ x y x = 2 * d₀ x y := by
      simp only [defect, (hd₀0 x x).mpr rfl, hd₀sym y x]; ring
    rw [h1, h2] at h
    have hα' : α * (2 * d₀ x y) = 2 * (α * d₀ x y) := by ring
    have hβ' : β * (2 * d₀ x y) = 2 * (β * d₀ x y) := by ring
    rw [hα', hβ'] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro x y z
    have h := hrel x y z
    have hnn : 0 ≤ defect d x y z := sub_nonneg.mpr (hdtri x y z)
    have hnn₀ : 0 ≤ defect d₀ x y z := sub_nonneg.mpr (hd₀tri x y z)
    constructor
    · intro h0
      rw [h0] at h
      exact le_antisymm (nonpos_of_mul_nonpos_right h.1 hα) hnn₀
    · intro h0
      simp only [h0, mul_zero] at h
      exact le_antisymm h.2 hnn
