import OMAStatements.S_mo_473435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => Set.Iic n, ?_, ?_, ?_⟩
  · intro n x hx
    exact le_trans hx (Nat.le_succ n)
  · intro n
    exact ⟨n, le_refl n, fun y hy => ⟨y, hy, hy, le_refl y⟩⟩
  · rintro ⟨x, _, hx⟩
    obtain ⟨z, _, hz1, hz2⟩ := hx (x + 1) (Set.mem_iUnion.mpr ⟨x + 1, Set.mem_Iic.mpr (le_refl _)⟩)
    have h1 : z ≤ x := hz1
    have h2 : x + 1 ≤ z := hz2
    omega
