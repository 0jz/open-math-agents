import OMAStatements.S_oeis_a234316

theorem OMA.solution : type_of% @OMA.S_oeis_a234316.main := by
  intro hG n hn
  obtain ⟨p, q, hp, hq, hpq⟩ := hG n hn
  let r := max p q
  have hr_mem : r ∈ (Finset.Icc n (2 * n)).filter fun x => x.Prime ∧ (2 * n - x).Prime := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · rcases le_total p q with h | h
      · simpa [r, max_eq_right h] using hq
      · simpa [r, max_eq_left h] using hp
    · rcases le_total p q with h | h
      · have hsub : 2 * n - r = p := by simp only [r, max_eq_right h]; omega
        rwa [hsub]
      · have hsub : 2 * n - r = q := by simp only [r, max_eq_left h]; omega
        rwa [hsub]
  have hpos : 0 < ((Finset.Icc n (2 * n)).filter fun x => x.Prime ∧ (2 * n - x).Prime).card :=
    Finset.card_pos.mpr ⟨r, hr_mem⟩
  rw [OMA.S_oeis_a234316.row, Finset.length_sort]
  omega
