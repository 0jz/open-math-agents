import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

namespace OMA.DRH1

lemma not_zero_mem {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ C : SimpleGraph (Fin 0),
      (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ := by
  intro h
  rcases h ⊥ with h1 | h1 <;> exact ((Nonempty.some h1).toHom ⟨0, hk⟩).elim0

lemma zero_mono {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (h0 : diagonalRamsey k = 0) :
    diagonalRamsey m = 0 := by
  by_contra hm
  unfold diagonalRamsey at hm h0
  rcases Nat.sInf_eq_zero.mp h0 with h | h
  · exact not_zero_mem hk h
  · have hne : {N : ℕ | ∀ C : SimpleGraph (Fin N),
        (⊤ : SimpleGraph (Fin m)).IsContained C ∨ (⊤ : SimpleGraph (Fin m)).IsContained Cᶜ}.Nonempty := by
      by_contra he
      exact hm (Nat.sInf_eq_zero.mpr (Or.inr (Set.not_nonempty_iff_eq_empty.mp he)))
    obtain ⟨N, hN⟩ := hne
    have hkm' : (⊤ : SimpleGraph (Fin k)).IsContained (⊤ : SimpleGraph (Fin m)) :=
      ⟨(SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hkm)).toCopy⟩
    have : N ∈ {N : ℕ | ∀ C : SimpleGraph (Fin N),
        (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ} := by
      intro C
      rcases hN C with h1 | h1
      · exact Or.inl (hkm'.trans h1)
      · exact Or.inr (hkm'.trans h1)
    rw [h] at this
    exact this

end OMA.DRH1

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro hC
  set a : ℕ → ℝ := fun k => Real.log (diagonalRamsey k : ℝ) / (k : ℝ) with ha
  have hcau : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hC m
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN n N hn le_rfl) hm
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcau
  by_cases hz : ∃ k₀, 1 ≤ k₀ ∧ diagonalRamsey k₀ = 0
  · obtain ⟨k₀, hk₀, h0⟩ := hz
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [OMA.DRH1.zero_mono hk₀ hk h0]
    have hk1 : (k : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hk₀ hk
      linarith
    rw [Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hk1)]
  · push Not at hz
    refine ⟨Real.exp ℓ, ((Real.continuous_exp.tendsto ℓ).comp hℓ).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos : (0 : ℝ) < diagonalRamsey k := by
      have := hz k hk
      exact_mod_cast Nat.pos_of_ne_zero this
    simp only [Function.comp, ha]
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
