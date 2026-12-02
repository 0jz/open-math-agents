import OMAStatements.S_mo_509120
import Mathlib

namespace OMA.W224A

theorem mp_unique {n : Type*} [Fintype n] [DecidableEq n] (A X Y : Matrix n n ℝ)
    (h1 : A * X * A = A) (h2 : X * A * X = X) (h3 : (A * X).transpose = A * X)
    (h4 : (X * A).transpose = X * A)
    (g1 : A * Y * A = A) (g2 : Y * A * Y = Y) (g3 : (A * Y).transpose = A * Y)
    (g4 : (Y * A).transpose = Y * A) : X = Y := by
  have hX : X = X * A * Y := by
    calc X = X * (A * X).transpose := by rw [h3, ← Matrix.mul_assoc, h2]
      _ = X * X.transpose * (A * Y * A).transpose := by
          rw [g1, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = X * (A * X).transpose * (A * Y).transpose := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = X * A * Y := by
          rw [h3, g3]; simp only [← Matrix.mul_assoc]; rw [h2]
  have hY : Y = X * A * Y := by
    calc Y = (Y * A).transpose * Y := by rw [g4, g2]
      _ = (A * X * A).transpose * Y.transpose * Y := by
          rw [h1, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (X * A).transpose * (Y * A).transpose * Y := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = X * A * Y := by
          rw [h4, g4, Matrix.mul_assoc, Matrix.mul_assoc, g2, Matrix.mul_assoc]
  rw [hX, ← hY]

end OMA.W224A

theorem OMA.solution : type_of% @OMA.S_mo_509120.main := by
  intro M hM N h1 h2 h3 h4
  set N0 : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 0, 0, 2/3, -1/3; 0, 0, 0, -1/3, 2/3; 0, 0, 0, 1/3, 1/3; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
    with hN0
  have e : N = N0 := by
    apply OMA.W224A.mp_unique M N N0 h1 h2 h3 h4 <;> subst hM <;> rw [hN0] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hs : ∑ i, ∑ j, N i j = 4 / 3 := by
    rw [e, hN0]; simp [Fin.sum_univ_five]; norm_num
  refine ⟨hs, ?_⟩
  rintro ⟨k, hk⟩
  rw [hs] at hk
  have h1 : (1 : ℝ) < k := by rw [← hk]; norm_num
  have h2 : (k : ℝ) < 2 := by rw [← hk]; norm_num
  have : (1 : ℤ) < k := by exact_mod_cast h1
  have : k < (2 : ℤ) := by exact_mod_cast h2
  omega
