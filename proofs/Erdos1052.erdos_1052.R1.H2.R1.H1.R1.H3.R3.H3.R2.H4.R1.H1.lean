import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1

/-! The 2-adic valuations of unitary perfect numbers with at most 16 prime factors are bounded. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R2.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R2.H4.R1
-- Credit: @asieke
-- H1 := ∃ A1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 16 →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →     (∀ z ∈ S, S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 41 / 40 →     3 ∣ n → 10 ≤ padicValNat 2 n →     (∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →     (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →       ∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113) →     4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →     padicValNat 2 n + 1 =       ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →     ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →     (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →     padicValNat 2 n ≤ A1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1.H1 := by
  let family (k : ℕ) : Set ℕ := {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  let candidates := ⋃ k ∈ Set.Iic (16 : ℕ), family k
  have hfinite : candidates.Finite :=
    (Set.finite_Iic (16 : ℕ)).biUnion fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨bound, hbound⟩ := (hfinite.image (padicValNat 2)).bddAbove
  refine ⟨bound, ?_⟩
  intro n hn hcard
  have hmem : n ∈ candidates := Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, hcard, hn, rfl⟩
  intros
  exact hbound (Set.mem_image_of_mem (padicValNat 2) hmem)

