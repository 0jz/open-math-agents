import OMAStatements.S_mo_487403
import Mathlib

private lemma angles : Real.arctan 2 + Real.arctan 3 = 3 * Real.arctan 1 ∧ Real.arctan 7 = 2 * Real.arctan 2 - Real.arctan 1 := by
  have h := @Real.arctan_add 2 (-1) (by norm_num)
  have i := @Real.arctan_add 3 (-1) (by norm_num)
  have j := @Real.arctan_add 7 (-2) (by norm_num)
  have k := @Real.arctan_add (1/3) (1/2) (by norm_num)
  norm_num [Real.arctan_neg] at h i j k
  have ha : Real.arctan 1 = Real.pi / 4 := by rw [Real.arctan_one]
  constructor <;> linarith [h, i, j, k]

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  obtain ⟨h,i⟩ := angles
  rw [show Real.arctan 3 = 3 * Real.arctan 1 - Real.arctan 2 by linarith, i]
  ring
