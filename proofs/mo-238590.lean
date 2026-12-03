import OMAStatements.S_mo_238590
import Mathlib

open OMA.S_mo_238590

 theorem OMA.solution : type_of% @OMA.S_mo_238590.main := by
  intro C hC
  let t := 1 / (C + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have he : t * (C + 1) = 1 := by dsimp [t]; field_simp [show C + 1 ≠ 0 by linarith]
  refine ⟨t, ht, by nlinarith [mul_pos ht hC], ?_, ?_, ?_, ?_⟩
  · nlinarith [congrArg (fun x : ℝ => x * t) he, sq_pos_of_pos ht]
  · simp [Matrix.det_fin_two, A, Matrix.one_apply] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A, abs_le] <;> constructor <;> nlinarith [sq_nonneg t]
