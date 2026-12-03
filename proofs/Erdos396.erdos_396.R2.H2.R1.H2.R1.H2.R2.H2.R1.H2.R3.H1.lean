import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

theorem OMA.aux_main : ∀ B M : ℕ, 0 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    M.primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime ∧ M.primeFactors.card ≤ B - 1 := by
  intro B M _ h
  have hsub : M.primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le,
      h p hpp (Nat.dvd_of_mem_primeFactors hp)⟩, hpp⟩
  refine ⟨hsub, ?_⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_filter_le (Finset.Icc 2 B) Nat.Prime
  rw [Nat.card_Icc] at h2
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H1 := OMA.aux_main
