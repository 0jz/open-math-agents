import OMAStatements.S_mo_424284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  have h (m : ZMod 3) : (∑ n : ZMod 3, f (m+n)) = ∑ n : ZMod 3, f n :=
    Fintype.sum_equiv (Equiv.addLeft m) (fun n => f (m+n)) f (fun _ => rfl)
  simp_rw [← Finset.mul_sum, h]
  rw [← Finset.sum_mul, pow_two]
