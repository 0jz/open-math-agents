import OMAStatements.S_mo_460923

open OMA.S_mo_460923 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro hmain
  let A : Mat 2 := !![1, 3 / 2; 0, 1]
  let M : Mat 2 := Matrix.diagonal ![9 / 5, 5 / 9]
  have hAdet : A.det = 1 := by
    simp [A, Matrix.det_fin_two]
  have hM : InSymmetricSpace M := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    · simp [M, Matrix.det_diagonal, Fin.prod_univ_two]
  have hle := hmain 2 A M hAdet hM
  have hMinv : M⁻¹ = Matrix.diagonal ![5 / 9, 9 / 5] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hB1 : (1 : Mat 2)⁻¹ * (A * 1 * A.transpose) = !![13 / 4, 3 / 2; 3 / 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hB2 : M⁻¹ * (A * M * A.transpose) = !![61 / 36, 25 / 54; 3 / 2, 1] := by
    rw [hMinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hc1 : ((1 : Mat 2)⁻¹ * (A * 1 * A.transpose)).charpoly =
      (X - C (4 : ℝ)) * (X - C (1 / 4 : ℝ)) := by
    rw [hB1, Matrix.charpoly_fin_two]
    have htr : (!![13 / 4, 3 / 2; 3 / 2, 1] : Mat 2).trace = 17 / 4 := by
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    have hdet : (!![13 / 4, 3 / 2; 3 / 2, 1] : Mat 2).det = 1 := by
      simp [Matrix.det_fin_two]; norm_num
    rw [htr, hdet]
    have h1 : C (17 / 4 : ℝ) = C (4 + 1 / 4 : ℝ) := by norm_num
    have h2 : C (1 : ℝ) = C (4 * (1 / 4) : ℝ) := by norm_num
    rw [h1, h2, map_add, map_mul]
    ring
  have hc2 : (M⁻¹ * (A * M * A.transpose)).charpoly =
      (X - C (9 / 4 : ℝ)) * (X - C (4 / 9 : ℝ)) := by
    rw [hB2, Matrix.charpoly_fin_two]
    have htr : (!![61 / 36, 25 / 54; 3 / 2, 1] : Mat 2).trace = 97 / 36 := by
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    have hdet : (!![61 / 36, 25 / 54; 3 / 2, 1] : Mat 2).det = 1 := by
      simp [Matrix.det_fin_two]; norm_num
    rw [htr, hdet]
    have h1 : C (97 / 36 : ℝ) = C (9 / 4 + 4 / 9 : ℝ) := by norm_num
    have h2 : C (1 : ℝ) = C (9 / 4 * (4 / 9) : ℝ) := by norm_num
    rw [h1, h2, map_add, map_mul]
    ring
  have hroots : ∀ a b : ℝ, ((X - C a) * (X - C b)).roots = {a} + {b} := by
    intro a b
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
      roots_X_sub_C, roots_X_sub_C]
  have hd1 : distance 1 (A * 1 * A.transpose) =
      Real.sqrt (2 * (Real.log 4) ^ 2) / 2 := by
    unfold distance
    rw [hc1, hroots, Multiset.map_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.sum_singleton]
    have hlog : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
      rw [one_div, Real.log_inv]
    rw [hlog, neg_sq, ← two_mul]
  have hd2 : distance M (A * M * A.transpose) =
      Real.sqrt (2 * (Real.log (9 / 4)) ^ 2) / 2 := by
    unfold distance
    rw [hc2, hroots, Multiset.map_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.sum_singleton]
    have hlog : Real.log (4 / 9 : ℝ) = -Real.log (9 / 4) := by
      rw [show (4 / 9 : ℝ) = (9 / 4)⁻¹ by norm_num, Real.log_inv]
    rw [hlog, neg_sq, ← two_mul]
  rw [hd1, hd2] at hle
  have hlog_pos : 0 < Real.log (9 / 4) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (9 / 4) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hsq_lt : 2 * (Real.log (9 / 4)) ^ 2 < 2 * (Real.log 4) ^ 2 := by
    nlinarith
  have hsqrt_lt : Real.sqrt (2 * (Real.log (9 / 4)) ^ 2) < Real.sqrt (2 * (Real.log 4) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hsq_lt
  linarith
