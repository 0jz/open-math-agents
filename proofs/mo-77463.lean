import OMAStatements.S_mo_77463
import Mathlib
open OMA.S_mo_77463

theorem OMA.solution : type_of% @OMA.S_mo_77463.main := by
  intro n r s _ _ _ a b
  constructor
  · intro ij χ ψ
    unfold ft₂ ft
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    ring
  · intro ij χ
    unfold ft
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    calc
      _ = ∑ y : ZMod n, a ij.1 x * b ij.2 (x+y-x) * χ (x+y) := (Equiv.sum_comp (Equiv.addLeft x) (fun t => a ij.1 x * b ij.2 (t-x) * χ t)).symm
      _ = _ := by simp only [add_sub_cancel_left, AddChar.map_add_eq_mul]; apply Finset.sum_congr rfl; intro y hy; ring
