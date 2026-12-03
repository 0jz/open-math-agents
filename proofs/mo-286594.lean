import OMAStatements.S_mo_286594

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  by_contra hcon
  have hdisj : Disjoint s (s.image (fun a => aᶜ)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    exact hcon ⟨bᶜ, ha, b, hb', fun i => by simp⟩
  have hcard : (s ∪ s.image (fun a => aᶜ)).card = 2 * s.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ compl_injective]
    ring
  have := Finset.card_le_univ (s ∪ s.image (fun a => aᶜ))
  rw [hcard, Fintype.card_finset, Fintype.card_fin] at this
  omega
