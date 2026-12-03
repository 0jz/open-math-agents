import OMAStatements.S_mo_224357
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224357.main := by
  intro n a b ha hb σ
  apply Monovary.sum_mul_comp_perm_le_sum_mul
  intro i j hij
  exact ha (le_of_not_ge (fun h => (not_le_of_gt hij) (hb h)))
