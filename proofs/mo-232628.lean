import OMAStatements.S_mo_232628
import Mathlib

open OMA.S_mo_232628

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X inst f h hb s t θ hθ h1
  unfold dual
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  calc
    _ ≤ (1-θ)*(f x+s*h x) + θ*(f x+t*h x) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (csInf_le (hb s) ⟨x, rfl⟩) (sub_nonneg.mpr h1)
      · exact mul_le_mul_of_nonneg_left (csInf_le (hb t) ⟨x, rfl⟩) hθ
    _ = _ := by ring
