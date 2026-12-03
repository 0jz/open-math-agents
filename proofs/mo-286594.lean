import OMAStatements.S_mo_286594

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hLarge
  have hIntersect : ¬ Disjoint s s.compls := by
    intro hDisjoint
    have hCard := Finset.card_le_card (Finset.subset_univ (s ∪ s.compls))
    rw [Finset.card_union_of_disjoint hDisjoint, Finset.card_compls,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin, ← two_mul] at hCard
    exact (not_le_of_gt hLarge) hCard
  obtain ⟨a, ha, haCompl⟩ := Finset.not_disjoint_iff.mp hIntersect
  exact ⟨aᶜ, Finset.mem_compls.mp haCompl, a, ha, fun _ => Finset.mem_compl⟩
