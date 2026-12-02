import OMAStatements.S_mo_273641
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ hrel
  set tx : ℂ := (x 0 0 + x 1 1) / 2
  set ty : ℂ := (y 0 0 + y 1 1) / 2
  set X : Matrix (Fin 2) (Fin 2) ℂ := x - tx • 1
  set Y : Matrix (Fin 2) (Fin 2) ℂ := y - ty • 1
  have hXtr : X 0 0 + X 1 1 = 0 := by simp [X, tx]; ring
  have hYtr : Y 0 0 + Y 1 1 = 0 := by simp [Y, ty]; ring
  have hx_eq : x = X + tx • 1 := by simp [X]
  have hy_eq : y = Y + ty • 1 := by simp [Y]
  have hcomm_eq : x * y - y * x = X * Y - Y * X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hXsq_scalar : ∃ lX : ℂ, X * X = lX • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ⟨X 0 0 ^ 2 + X 0 1 * X 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination (X 0 1) * hXtr
    · linear_combination (X 1 0) * hXtr
    · linear_combination (X 1 1 - X 0 0) * hXtr
  have hYsq_scalar : ∃ lY : ℂ, Y * Y = lY • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ⟨Y 0 0 ^ 2 + Y 0 1 * Y 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination (Y 0 1) * hYtr
    · linear_combination (Y 1 0) * hYtr
    · linear_combination (Y 1 1 - Y 0 0) * hYtr
  set C : Matrix (Fin 2) (Fin 2) ℂ := X * Y - Y * X
  have hCtr : C 0 0 + C 1 1 = 0 := by
    simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hCsq_scalar : ∃ lC : ℂ, C * C = lC • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ⟨C 0 0 ^ 2 + C 0 1 * C 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination (C 0 1) * hCtr
    · linear_combination (C 1 0) * hCtr
    · linear_combination (C 1 1 - C 0 0) * hCtr
  obtain ⟨lX, hXsq⟩ := hXsq_scalar
  obtain ⟨lY, hYsq⟩ := hYsq_scalar
  obtain ⟨lC, hCsq⟩ := hCsq_scalar
  have hlin : (2 * tx) • X + (2 * ty) • Y = 0 := by
    have hrel' : (2 * tx) • X + (2 * ty) • Y =
        (1 + lC - (lX + tx ^ 2 + lY + ty ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hx2 : x ^ 2 = (lX + tx ^ 2) • 1 + (2 * tx) • X := by
        rw [sq, hx_eq, add_mul, mul_add, hXsq]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hy2 : y ^ 2 = (lY + ty ^ 2) • 1 + (2 * ty) • Y := by
        rw [sq, hy_eq, add_mul, mul_add, hYsq]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hc2 : (x * y - y * x) ^ 2 = lC • 1 := by
        rw [sq, hcomm_eq]; exact hCsq
      rw [hx2, hy2, hc2] at hrel
      ext i j
      have hij := congrFun (congrFun hrel i) j
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linear_combination hij
    have h00 := congrFun (congrFun hrel' 0) 0
    have h11 := congrFun (congrFun hrel' 1) 1
    simp at h00 h11
    have hsc : 1 + lC - (lX + tx ^ 2 + lY + ty ^ 2) = 0 := by
      linear_combination (-(h00 + h11) + (2 * tx) * hXtr + (2 * ty) * hYtr) / 2
    rw [hrel', hsc, zero_smul]
  have htxC : (2 * tx) • C = 0 := by
    have hXlin : (2 * tx) • X = -((2 * ty) • Y) := eq_neg_of_add_eq_zero_left hlin
    calc (2 * tx) • C = ((2 * tx) • X) * Y - Y * ((2 * tx) • X) := by
            simp [C, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      _ = (-((2 * ty) • Y)) * Y - Y * (-((2 * ty) • Y)) := by rw [hXlin]
      _ = 0 := by simp [Matrix.smul_mul, Matrix.mul_smul]
  have htyC : (2 * ty) • C = 0 := by
    have hYlin : (2 * ty) • Y = -((2 * tx) • X) := eq_neg_of_add_eq_zero_right hlin
    calc (2 * ty) • C = X * ((2 * ty) • Y) - ((2 * ty) • Y) * X := by
            simp [C, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      _ = X * (-((2 * tx) • X)) - (-((2 * tx) • X)) * X := by rw [hYlin]
      _ = 0 := by simp [Matrix.smul_mul, Matrix.mul_smul]
  have hXC : X * C + C * X = 0 := by
    calc X * C + C * X = (X * X) * Y - Y * (X * X) := by
            simp [C, mul_sub, sub_mul, mul_assoc]
      _ = (lX • 1) * Y - Y * (lX • 1) := by rw [hXsq]
      _ = 0 := by simp [Matrix.smul_mul, Matrix.mul_smul]
  have hYC : Y * C + C * Y = 0 := by
    calc Y * C + C * Y = X * (Y * Y) - (Y * Y) * X := by
            simp [C, mul_sub, sub_mul, mul_assoc]
      _ = X * (lY • 1) - (lY • 1) * X := by rw [hYsq]
      _ = 0 := by simp [Matrix.smul_mul, Matrix.mul_smul]
  have hxC : x * C + C * x = 0 := by
    rw [hx_eq]
    calc (X + tx • 1) * C + C * (X + tx • 1)
        = (X * C + C * X) + (2 * tx) • C := by
            simp [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, two_mul, add_smul]
            abel
      _ = 0 := by rw [hXC, htxC, add_zero]
  have hyC : y * C + C * y = 0 := by
    rw [hy_eq]
    calc (Y + ty • 1) * C + C * (Y + ty • 1)
        = (Y * C + C * Y) + (2 * ty) • C := by
            simp [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, two_mul, add_smul]
            abel
      _ = 0 := by rw [hYC, htyC, add_zero]
  rw [hcomm_eq]
  constructor
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hxC, smul_zero]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hyC, smul_zero]
