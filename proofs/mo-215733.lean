import OMAStatements.S_mo_215733

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hdet r I output x
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  simp only [output, I, r, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, -, rfl⟩, hx⟩
    exact ⟨hx, k, rfl⟩
  · rintro ⟨hx, k, rfl⟩
    refine ⟨⟨k, fun i => ?_, rfl⟩, hx⟩
    have hk : (fun i => (k i : ℝ)) = A⁻¹ *ᵥ (A *ᵥ (fun i => (k i : ℝ))) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
    have hki : (k i : ℝ) = ∑ j, A⁻¹ i j * (A *ᵥ (fun i => (k i : ℝ))) j := by
      have := congrFun hk i
      simpa only [Matrix.mulVec, dotProduct] using this
    have hb : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      rw [hki]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    constructor
    · rw [neg_le, Int.le_floor]
      push_cast
      linarith [neg_abs_le (k i : ℝ)]
    · rw [Int.le_floor]
      linarith [le_abs_self (k i : ℝ)]
