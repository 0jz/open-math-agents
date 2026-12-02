import OMAStatements.S_mo_425996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [← (Equiv.subRight t).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [← mul_assoc, ← hχ, add_sub_cancel]
