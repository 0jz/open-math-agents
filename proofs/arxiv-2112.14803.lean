import OMAStatements.S_arxiv_2112_14803

open OMA.S_arxiv_2112_14803

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_14803.main := by
  intro F _ _ _hcard k _hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨a, b, rfl⟩
    rfl
  · intro t
    constructor
    · rintro ⟨a, b, h⟩
      have h0 := congrFun h 0
      simp at h0
      exact h0
    · rintro rfl
      refine ⟨1, 0, ?_⟩
      ext i
      fin_cases i <;> simp
  · rintro ⟨a, b, h⟩
    have h0 := congrFun h 0
    simp at h0
  · intro heq
    have hmem : (![0, 1, k, 0] : Fin 4 → F) ∈ line k := by
      refine ⟨0, 1, ?_⟩
      ext i
      fin_cases i <;> simp
    rw [heq] at hmem
    have h1 : (![0, 1, k, 0] : Fin 4 → F) 1 = 0 := hmem.2
    simp at h1
