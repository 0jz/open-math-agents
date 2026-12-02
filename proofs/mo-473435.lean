import OMAStatements.S_mo_473435
import Mathlib

open OMA.S_mo_473435

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun x y => y ≤ x, fun n => Set.Iic n, ?_, ?_, ?_⟩
  · intro n x hx
    exact le_trans hx (Nat.le_succ n)
  · intro n
    refine ⟨n, Set.mem_Iic.mpr le_rfl, fun y hy => ⟨n, Set.mem_Iic.mpr le_rfl, le_rfl, hy⟩⟩
  · rintro ⟨x, _, hx⟩
    have hy : x + 1 ∈ ⋃ n : ℕ, Set.Iic n :=
      Set.mem_iUnion.mpr ⟨x + 1, Set.mem_Iic.mpr le_rfl⟩
    obtain ⟨z, _, hzx, hxz⟩ := hx (x + 1) hy
    omega
