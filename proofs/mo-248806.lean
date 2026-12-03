import OMAStatements.S_mo_248806

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hw
    by_cases h : k = 1
    · subst k
      have hcount := hw.1
      simp at hcount
    · have hlt : 1 < k := lt_of_le_of_ne hk (Ne.symm h)
      have hcount : List.count 1 [k, 1] = 1 := by
        simp [h]
      exact hw.2 1 hlt hcount
  · intro hw
    have hcount := hw.1
    simp at hcount
  · refine ⟨by decide, ?_⟩
    intro b hb
    have hsmall : b = 0 ∨ b = 1 := by omega
    rcases hsmall with rfl | rfl <;> decide
