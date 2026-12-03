import OMAStatements.S_mo_468371
import Mathlib

open OMA.S_mo_468371

private lemma testU : U (fun p => p.1) = fun p => Complex.exp p.2 := by
  funext p
  simp [U, dx]

private lemma testV : V (fun p => p.1) = fun p => p.1 * Complex.exp p.2 := by
  funext p
  simp [V, dx, dy]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro h
  have e := h.1 (fun p => p.1) differentiable_fst
  rw [testU, testV] at e
  have z := congrFun e ((0, 0) : ℂ × ℂ)
  norm_num [U, V, dx, dy, Complex.deriv_exp] at z
