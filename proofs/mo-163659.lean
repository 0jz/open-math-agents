import OMAStatements.S_mo_163659

open OMA.S_mo_163659

lemma OMA.mo163659_inverse_squares {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A.det = 1) :
    entrySquares A⁻¹ = minorSquares A := by
  have hInv : A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]
  rw [hInv, entrySquares, minorSquares]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, mul_pow]
  have hsign (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul]

lemma OMA.mo163659_entry_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ entrySquares A := by
  unfold entrySquares
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hA x C
  unfold frobeniusNorm
  rw [OMA.mo163659_inverse_squares A hA]
  constructor
  · rw [max_lt_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      have hx := lt_of_le_of_lt (Real.sqrt_nonneg (entrySquares A)) h₁
      exact ⟨hx, (Real.sqrt_lt' hx).mp h₁, (Real.sqrt_lt' hx).mp h₂⟩
    · rintro ⟨hx, h₁, h₂⟩
      exact ⟨(Real.sqrt_lt' hx).mpr h₁, (Real.sqrt_lt' hx).mpr h₂⟩
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (OMA.mo163659_entry_nonneg A)]
