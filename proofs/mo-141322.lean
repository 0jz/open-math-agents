import OMAStatements.S_mo_141322

open OMA.S_mo_141322
open scoped Matrix

lemma mo141322_mat3 (a x : ℝ) :
    Matrix.scalar (Fin 3) x - M 3 a = !![x, -a, 0; -a, x, -(a^2); 0, -(a^2), x] := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, M, Matrix.of_apply, w]
  fin_cases i <;> fin_cases j <;> norm_num

lemma mo141322_mat4 (a x : ℝ) :
    Matrix.scalar (Fin 4) x - M 4 a =
      !![x, -a, 0, 0; -a, x, -(a^2), 0; 0, -(a^2), x, -(a^2); 0, 0, -(a^2), x] := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, M, Matrix.of_apply, w]
  fin_cases i <;> fin_cases j <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  rw [mo141322_mat3, mo141322_mat4]
  constructor <;> simp only [norm_det] <;> ring
