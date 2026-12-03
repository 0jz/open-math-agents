import OMAStatements.S_arxiv_1902_01766

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01766.main := by
  intro n k s A B Q U₁ U₂ W H hQ hW hnest hArnoldi hH i j hij
  have hLower : (Q * U₂)ᴴ * (Q * U₁) = U₂ᴴ * U₁ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q U₁,
      hQ, Matrix.one_mul]
  have hProjection :
      (fromRows (Q * U₁) (Q * U₂))ᴴ *
        (fromBlocks A B 1 0 * fromRows (Q * U₁) (Q * U₂)) =
        H.submatrix Fin.castSucc id := by
    rw [hArnoldi, hnest, Matrix.conjTranspose_submatrix]
    rw [← Matrix.submatrix_id_id (W * H)]
    erw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose] at hProjection
  erw [Matrix.fromCols_mul_fromRows] at hProjection
  rw [hLower, Matrix.conjTranspose_mul] at hProjection
  rw [hProjection]
  exact hH i.castSucc j hij
