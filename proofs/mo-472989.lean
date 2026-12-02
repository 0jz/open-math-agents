import OMAStatements.S_mo_472989

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB A
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 ⇑(hB.eigenvectorBasis i), ?_, ?_⟩
  · intro i
    have h := hB.mulVec_eigenvectorBasis i
    ext (u | k)
    · simp [A, fromBlocks_mulVec]
    · simp [A, fromBlocks_mulVec, h]
  · intro i j
    have ho := hB.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at ho
    have h := ho i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h ⊢
    rw [← h]
    simp [mul_comm]
