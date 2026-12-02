import OMAStatements.S_mo_208109

open Matrix

private lemma isHermitian_D {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (OMA.S_mo_208109.D x).IsHermitian := by
  ext i j
  simp [OMA.S_mo_208109.D, dist_comm]

private lemma isHermitian_H {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (OMA.S_mo_208109.H x).IsHermitian := by
  ext i j
  simp [OMA.S_mo_208109.H, dist_comm]

private lemma sum_sq_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    ∑ i, (hM.eigenvalues i) ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal hM.eigenvalues
  have hspec : M = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hMM : M * M = U * (D * D) * star U := by
    calc M * M
        = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by simp only [hU1, Matrix.mul_one, Matrix.mul_assoc]
  have htr1 : (M * M).trace = ∑ i, (hM.eigenvalues i) ^ 2 := by
    rw [hMM, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
    simp [D, Matrix.trace, diagonal_mul_diagonal, sq]
  have htr2 : (M * M).trace = ∑ i, ∑ j, (M i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : M j i = M i j := by
      have := hM.apply i j
      simpa using this
    rw [hij, sq]
  rw [← htr1, htr2]

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  refine ⟨isHermitian_D x, isHermitian_H x, ?_⟩
  have hsD : ∑ i, ((isHermitian_D x).eigenvalues i) ^ 2 =
      ∑ i, ∑ j, OMA.S_mo_208109.H x i j := by
    rw [sum_sq_eigenvalues]
    simp [OMA.S_mo_208109.D, OMA.S_mo_208109.H]
  have hsH : ∑ i, ((isHermitian_H x).eigenvalues i) ^ 2 =
      ∑ i, ∑ j, (OMA.S_mo_208109.H x i j) ^ 2 :=
    sum_sq_eigenvalues (isHermitian_H x)
  refine ⟨hsD, ?_, ?_⟩
  · rw [hsD, hsH]
    simpa [Fintype.sum_prod_type] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin n × Fin n)))
        (f := fun p => OMA.S_mo_208109.H x p.1 p.2)
        (fun p _ => sq_nonneg _)
  · rw [hsD, hsH]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun p => OMA.S_mo_208109.H x p.1 p.2)
    simpa [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod, sq] using hcs
