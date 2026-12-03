import OMAStatements.S_mo_224992
import Mathlib

open OMA.S_mo_224992

theorem OMA.solution : type_of% @OMA.S_mo_224992.main := by
  let cat : Nat → Nat → Nat := fun x y => x + y + 1
  let subtext : Nat → Nat → Prop := fun x y =>
    y = x ∨ ∃ z w, x = cat y z ∨ x = cat z y ∨ x = cat (cat z y) w
  refine ⟨Nat, cat, 0, 0, subtext, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    dsimp [cat]
    omega
  · intro x y z w h
    dsimp [cat] at h ⊢
    by_cases hx : x = z
    · left
      constructor
      · exact hx
      · omega
    · by_cases hle : x ≤ z
      · right
        refine ⟨z - x - 1, ?_⟩
        left
        constructor <;> omega
      · right
        refine ⟨x - z - 1, ?_⟩
        right
        constructor <;> omega
  · intro x y h
    dsimp [cat] at h
    omega
  · intro x y h
    dsimp [cat] at h
    omega
  · intro x y
    rfl
