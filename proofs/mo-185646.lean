import OMAStatements.S_mo_185646

lemma OMA.exists_coordinate_ne {ι K : Type*} {s t : ι → K} (h : s ≠ t) :
    ∃ j, s j ≠ t j := by
  classical
  by_contra! hEq
  exact h (funext hEq)

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  intro K _ d n f s t
  constructor
  · rintro ⟨hst, hf⟩
    obtain ⟨j, hj⟩ := OMA.exists_coordinate_ne hst
    refine ⟨fun i => if i = j then (s j - t j)⁻¹ else 0, hf, ?_⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hj)]
    · intro i _ hi
      simp [hi]
  · rintro ⟨u, hf, hu⟩
    refine ⟨?_, hf⟩
    rintro rfl
    simp at hu
