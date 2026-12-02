import OMAStatements.S_mo_164933

open scoped Matrix Kronecker

lemma OMA.regression_kron_transpose {n : ℕ} (X : Matrix (Fin n) (Fin 2) ℝ) :
    (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
  change ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) ⊗ₖ Xᵀ =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ
  rw [Matrix.transpose_one]

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n X S hG hS I D V G C
  have hDt : Dᵀ = I ⊗ₖ Xᵀ := OMA.regression_kron_transpose X
  have hV : V⁻¹ = S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [V]
    rw [Matrix.inv_kronecker, inv_one]
  have hA : Dᵀ * V⁻¹ = S⁻¹ ⊗ₖ Xᵀ := by
    rw [hDt, hV, ← Matrix.mul_kronecker_mul]
    simp [I]
  have hSd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hN : Dᵀ * V⁻¹ * D = S⁻¹ ⊗ₖ G := by
    rw [hA]
    dsimp only [D]
    rw [← Matrix.mul_kronecker_mul]
    simp [I, G]
  have hC : C = S ⊗ₖ G⁻¹ := by
    dsimp only [C]
    rw [hN, Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv S hSd]
  constructor
  · rw [Matrix.mul_assoc, hA, hC, ← Matrix.mul_kronecker_mul,
      Matrix.mul_nonsing_inv S hSd]
  · intro r j
    rw [hC]
    rfl
