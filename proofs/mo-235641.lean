import OMAStatements.S_mo_235641
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  calc
    _ = ∑ j, ∑ i, p i * A i j * B j k := Finset.sum_comm
    _ = ∑ j, ∑ i, q i * C i j * B j k := by simp only [← Finset.sum_mul, h]
    _ = _ := Finset.sum_comm
