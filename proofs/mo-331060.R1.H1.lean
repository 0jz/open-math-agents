import OMAReductions.R_mo_331060_R1

-- Step mo-331060.R1.H1: hypothesis H1 of reduction mo-331060.R1
-- {1, 2, 5}: 1*2 - 1 = 1, 1*5 - 1 = 4, 2*5 - 1 = 9.

open OMA.S_mo_331060 in
theorem OMA.solution : OMA.R_mo_331060_R1.H1 := by
  show 3 ∈ {n : ℕ | ∃ s : Finset ℕ, s.card = n ∧ Good s}
  refine ⟨{1, 2, 5}, by decide, ?_, ?_⟩
  · decide
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) h <;> simp at h
    all_goals first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
