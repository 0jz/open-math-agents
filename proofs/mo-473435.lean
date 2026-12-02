import OMAStatements.S_mo_473435
import Mathlib

open OMA.S_mo_473435

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun x y => y ≤ x, fun n => Set.Iic n, ?_, ?_, ?_⟩
  · intro n x hx
    exact le_trans hx (Nat.le_succ n)
  · intro n
    refine ⟨n, Set.mem_Iic.mpr le_rfl, ?_⟩
    intro y hy
    exact ⟨n, Set.mem_Iic.mpr le_rfl, Nat.le_refl n, hy⟩
  · rintro ⟨x, _, h⟩
    obtain ⟨z, _, hz, hy⟩ := h (x+1) (Set.mem_iUnion.mpr ⟨x+1, Set.mem_Iic.mpr le_rfl⟩)
    exact (Nat.not_succ_le_self x) (Nat.le_trans hy hz)
