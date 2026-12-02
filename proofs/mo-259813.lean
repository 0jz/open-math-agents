import OMAStatements.S_mo_259813

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB
  dsimp only
  set U := hB.isHermitian.eigenvectorUnitary
  set M : Matrix n n ℝ := conjStarAlgAut ℝ _ (star U) A
  have hM_eq : M = (star U : Matrix n n ℝ) * A * (U : Matrix n n ℝ) := by
    simp [M, Unitary.conjStarAlgAut_apply]
  have hU_mul_star : (U : Matrix n n ℝ) * (star U : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hstar_mul_U : (star U : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hM_pos : M.PosDef := by
    rw [hM_eq]
    have hU_inj : Function.Injective (Matrix.mulVec (U : Matrix n n ℝ)) := by
      intro x y hxy
      have := congrArg (Matrix.mulVec (star U : Matrix n n ℝ)) hxy
      simpa [Matrix.mulVec_mulVec, hstar_mul_U] using this
    simpa [Unitary.coe_star, Matrix.star_eq_conjTranspose] using hA.conjTranspose_mul_mul_same hU_inj
  have hA_diag_pos : ∀ i, 0 < A i i := fun _ => hA.diag_pos
  have hM_diag_pos : ∀ i, 0 < M i i := fun _ => hM_pos.diag_pos
  have hAtr_pos : 0 < A.trace := by
    rw [Matrix.trace]
    exact Finset.sum_pos (fun i _ => hA_diag_pos i) Finset.univ_nonempty
  have hAtr_ne : A.trace ≠ 0 := ne_of_gt hAtr_pos
  have hw_pos : ∀ i, 0 < M i i / A.trace := fun i => div_pos (hM_diag_pos i) hAtr_pos
  have hM_trace : M.trace = A.trace := by
    rw [hM_eq, Matrix.trace_mul_cycle, hU_mul_star, one_mul]
  have hw_sum : (∑ i, M i i / A.trace) = 1 := by
    rw [← Finset.sum_div]
    change M.trace / A.trace = 1
    rw [hM_trace, div_self hAtr_ne]
  have hB_spec : B = (U : Matrix n n ℝ) * Matrix.diagonal hB.isHermitian.eigenvalues *
      (star U : Matrix n n ℝ) := by
    have h := hB.isHermitian.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply] using h
  have hAB_trace : (A * B).trace = ∑ i, M i i * hB.isHermitian.eigenvalues i := by
    have h1 : (A * B).trace = (M * Matrix.diagonal hB.isHermitian.eigenvalues).trace := by
      calc (A * B).trace
          = (A * ((U : Matrix n n ℝ) * Matrix.diagonal hB.isHermitian.eigenvalues *
              (star U : Matrix n n ℝ))).trace := by conv_lhs => rw [hB_spec]
        _ = (((A * (U : Matrix n n ℝ)) * Matrix.diagonal hB.isHermitian.eigenvalues) *
              (star U : Matrix n n ℝ)).trace := by simp [Matrix.mul_assoc]
        _ = ((star U : Matrix n n ℝ) * ((A * (U : Matrix n n ℝ)) *
              Matrix.diagonal hB.isHermitian.eigenvalues)).trace := Matrix.trace_mul_comm _ _
        _ = (((star U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) *
              Matrix.diagonal hB.isHermitian.eigenvalues).trace := by simp [Matrix.mul_assoc]
        _ = (M * Matrix.diagonal hB.isHermitian.eigenvalues).trace := by rw [← hM_eq]
    rw [h1, Matrix.trace]
    simp [Matrix.mul_diagonal]
  have hratio : (A * B).trace / A.trace = ∑ i, (M i i / A.trace) * hB.isHermitian.eigenvalues i := by
    rw [hAB_trace, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨hw_pos, hw_sum, hratio, ?_⟩
  set c : ℝ := (A * B).trace / A.trace
  have hc_pos : 0 < c := by
    rw [show c = ∑ i, (M i i / A.trace) * hB.isHermitian.eigenvalues i from hratio]
    exact Finset.sum_pos
      (fun i _ => mul_pos (hw_pos i) (hB.eigenvalues_pos i))
      Finset.univ_nonempty
  refine ⟨c • (1 : Matrix n n ℝ), Matrix.PosDef.one.smul hc_pos, by simp, ?_⟩
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hAtr_ne
