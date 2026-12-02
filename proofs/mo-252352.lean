import OMAStatements.S_mo_252352
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  let p : ℝ[X] := (X - C 1) * (X - C (-1))
  have hd : p.natDegree = 2 := by
    unfold p
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C] 
  have he : p.comp (-X) = p := by
    simp [p, mul_comp, sub_comp]
    <;> ring
  have hr : p.roots.card = p.natDegree := by
    rw [hd]
    unfold p
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
    rfl
  obtain ⟨q, _, _, eq⟩ := h 1 p (by decide) (by simpa using hd) he hr
  have e := congrArg (Polynomial.eval (0 : ℝ)) eq
  simp [p, eval_comp] at e
  nlinarith [sq_nonneg (q.eval 0)]
