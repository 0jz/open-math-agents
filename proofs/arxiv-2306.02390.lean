import OMAStatements.S_arxiv_2306_02390
import Mathlib

open OMA.S_arxiv_2306_02390

private def ybar2 (F : Type) [Field F] : Matrix (Fin 9) (Fin 9) F :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 0, -2;
     0, 0, 0, 0, 0, 0, 0, 0, -2;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1 / 2, 0, 1]

private lemma mul_apply_fin9 {F : Type} [Field F] (A B : Matrix (Fin 9) (Fin 9) F) (i j : Fin 9) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
      A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j + A i 8 * B 8 j := by
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma xbar_sq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    xbar F a ^ 2 = 1 := by
  rw [sq]
  ext i j
  rw [mul_apply_fin9]
  fin_cases i <;> fin_cases j <;>
    dsimp [xbar, Matrix.one_apply] <;>
    first | ring | (field_simp [h2, ha]; ring)

private lemma ybar_mul_ybar {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    ybar F * ybar F = ybar2 F := by
  ext i j
  rw [mul_apply_fin9]
  fin_cases i <;> fin_cases j <;>
    dsimp [ybar, ybar2] <;>
    first | ring | (field_simp [h2]; ring)

private lemma ybar_cube {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    ybar F ^ 3 = 1 := by
  rw [show ybar F ^ 3 = (ybar F * ybar F) * ybar F by simp [pow_succ, pow_zero], ybar_mul_ybar h2]
  ext i j
  rw [mul_apply_fin9]
  fin_cases i <;> fin_cases j <;>
    dsimp [ybar, ybar2, Matrix.one_apply] <;>
    first | ring | (field_simp [h2]; ring)

private lemma ybar_det {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).det = 1 := by
  let π : Equiv.Perm (Fin 9) :=
    { toFun := ![2, 0, 1, 7, 3, 5, 8, 4, 6]
      invFun := ![1, 2, 0, 4, 7, 5, 8, 3, 6]
      left_inv := by decide
      right_inv := by decide }
  have hsign : (Equiv.Perm.sign π : F) = -1 := by
    have hs : Equiv.Perm.sign π = -1 := by decide
    rw [hs]; simp
  let E : Matrix (Fin 9) (Fin 9) F := Matrix.transvection 6 5 (-2)
  have hdetE : E.det = 1 := Matrix.det_transvection_of_ne 6 5 (by decide) (-2)
  let U : Matrix (Fin 9) (Fin 9) F := (E * ybar F).submatrix id π
  have hU_entry : ∀ i j : Fin 9,
      U i j = (E * ybar F) i (π j) := fun _ _ => rfl
  have htri : U.BlockTriangular id := by
    intro i j hij
    rw [hU_entry, mul_apply_fin9]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) |
        (dsimp [E, π, ybar, Matrix.transvection, Matrix.one_apply, Matrix.single]; ring)
  have hdetU : U.det = -1 := by
    rw [Matrix.BlockTriangular.det htri, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    simp only [hU_entry, mul_apply_fin9]
    dsimp [E, π, ybar, Matrix.transvection, Matrix.one_apply, Matrix.single]
    field_simp [h2]
    ring
  have hrel : U.det = (Equiv.Perm.sign π : F) * (E * ybar F).det := by
    dsimp only [U]
    rw [Matrix.det_permute', Matrix.det_transpose]
    simp [Matrix.submatrix_id_id]
  rw [Matrix.det_mul, hdetE, one_mul, hsign, hdetU] at hrel
  linear_combination -hrel

private lemma xbar_isometry {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  have hstep : J F * xbar F a = (xbar F a).transpose * J F := by
    ext i j
    rw [mul_apply_fin9, mul_apply_fin9]
    fin_cases i <;> fin_cases j <;>
      dsimp [xbar, J, Matrix.transpose_apply] <;> ring
  rw [Matrix.mul_assoc, hstep, ← Matrix.mul_assoc]
  have htx : (xbar F a).transpose * (xbar F a).transpose = 1 := by
    rw [← Matrix.transpose_mul, ← sq, xbar_sq h2 ha, Matrix.transpose_one]
  rw [htx, Matrix.one_mul]

private lemma ybar_isometry {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  have hstep : J F * ybar F = (ybar2 F).transpose * J F := by
    ext i j
    rw [mul_apply_fin9, mul_apply_fin9]
    fin_cases i <;> fin_cases j <;>
      dsimp [ybar, ybar2, J, Matrix.transpose_apply] <;>
      first | ring | (field_simp [h2]; ring)
  rw [Matrix.mul_assoc, hstep, ← Matrix.mul_assoc]
  have hty : (ybar F).transpose * (ybar2 F).transpose = 1 := by
    rw [← Matrix.transpose_mul, ← ybar_mul_ybar h2]
    have h3' : ybar F * ybar F * ybar F = 1 := by
      simpa [pow_succ, pow_zero] using ybar_cube h2
    rw [h3', Matrix.transpose_one]
  rw [hty, Matrix.one_mul]

private lemma xy_trace {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    mul_apply_fin9]
  dsimp [xbar, ybar]
  field_simp [h2, ha]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  exact ⟨xbar_sq h2 ha, ybar_cube h2, ybar_det h2, xbar_isometry h2 ha, ybar_isometry h2,
    xy_trace h2 ha⟩
