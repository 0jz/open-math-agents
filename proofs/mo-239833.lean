import OMAStatements.S_mo_239833
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h : ((a : ℝ) / (q : ℝ)) * (x + q) + b =
      (((a : ℝ) / (q : ℝ)) * x + b) + (a : ℤ) := by
    field_simp
    ring
  rw [h]
  norm_num
