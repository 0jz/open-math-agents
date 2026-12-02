import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

-- Step CunninghamChain.infinitely_many_secondKind_chains.R1.H2.R1.H1
-- Credit: @edward

private lemma secondKindTerm_six_mul_add_one (m i : ℕ) :
    CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
  induction i with
  | zero => simp [CunninghamChain.secondKindTerm]
  | succ i ih =>
    simp only [CunninghamChain.secondKindTerm, ih]
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have hmul : 2 * (6 * 2 ^ i * m + 1) = 6 * (2 * 2 ^ i) * m + 2 := by ring
    rw [hpow, hmul]
    omega

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro h k hk
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨m, hm, hprimes, hcomp⟩ := h k hk a
  refine ⟨6 * m + 1, ?_, ?_⟩
  · refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      rw [secondKindTerm_six_mul_add_one]
      exact hprimes i hi
    · rw [secondKindTerm_six_mul_add_one]
      exact hcomp
  · omega
