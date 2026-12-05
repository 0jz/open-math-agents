import OMAStatements.S_mo_358297

open OMA.S_mo_358297

theorem OMA.solution : type_of% @OMA.S_mo_358297.main := by
  constructor
  · rintro e ⟨i, j, hij⟩
    unfold edgeCount
    have hsub : (Finset.univ.filter fun x : Fin 2 × Fin 2 => e x.1 x.2 = true) ⊆
        Finset.univ.erase (i, j) := by
      intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      simpa [hij] using (Finset.mem_filter.mp hx).2
    calc
      _ ≤ (Finset.univ.erase (i, j)).card := Finset.card_le_card hsub
      _ = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (i, j))]
        decide
  · refine ⟨fun i j => !(i == 0 && j == 0), ⟨0, 0, rfl⟩, ?_⟩
    decide
