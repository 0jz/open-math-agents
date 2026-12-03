import OMAStatements.S_arxiv_2209_06757

open OMA.S_arxiv_2209_06757

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  intro n A₀ Aτ τ _ root hroot
  rcases hroot with ⟨v, hv_ne, hv_eq⟩
  let u : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm v
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hv_ne
    have := congrArg (EuclideanSpace.equiv (Fin n) ℂ) h0
    simpa [u] using this
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hle := Matrix.l2_opNorm_mulVec (characteristicMatrix A₀ Aτ τ root) u
  have hmul : (EuclideanSpace.equiv (Fin n) ℂ).symm ((characteristicMatrix A₀ Aτ τ root).mulVec u) =
      root • u := by
    have hu_coe : (u : Fin n → ℂ) = v := rfl
    rw [hu_coe, hv_eq]
    rfl
  rw [hmul, norm_smul] at hle
  exact le_of_mul_le_mul_right hle hu_pos
