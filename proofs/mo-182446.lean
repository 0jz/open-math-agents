import OMAStatements.S_mo_182446
import Mathlib

open OMA.S_mo_182446 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182446.main) := by
  intro h
  have hc := (h 2 (fun k => if k = 1 then 1 / 100 else if k = 2 then 99 / 100 else 0) 1 1 1 3
    (fun k => by split_ifs <;> norm_num) (by simp [Finset.sum_range_succ]; norm_num) (by simp)
    zero_le_one le_rfl zero_le_one le_rfl zero_le_one le_rfl (by decide)).2
    (show (1 / 16 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 / 4 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp [f, f1, g, gd, Finset.sum_range_succ] at hc
  norm_num at hc
