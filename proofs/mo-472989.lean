import OMAStatements.S_mo_472989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB A
  set e := hB.eigenvectorBasis with he
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (fun k => e i k), ?_, ?_⟩
  · intro i
    have h := hB.mulVec_eigenvectorBasis i
    rw [← he] at h
    have hc : (Sum.elim (0 : Unit → ℝ) (fun k => e i k)) ∘ Sum.inl = 0 := by
      funext x; simp
    have hd : (Sum.elim (0 : Unit → ℝ) (fun k => e i k)) ∘ Sum.inr = fun k => e i k := by
      funext x; simp
    simp only [A, Matrix.fromBlocks_mulVec, hc, hd, Matrix.mulVec_zero, Matrix.zero_mulVec,
      add_zero, zero_add]
    funext x
    rcases x with x | x
    · simp
    · simp only [Sum.elim_inr, Pi.smul_apply]
      exact congrFun h x
  · intro i j
    have h := (orthonormal_iff_ite.mp e.orthonormal) i j
    rw [← h]
    simp [dotProduct, Fintype.sum_sum_type, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
