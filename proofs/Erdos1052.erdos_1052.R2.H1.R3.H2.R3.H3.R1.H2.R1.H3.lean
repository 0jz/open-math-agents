import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R1

theorem OMA.aux_main : ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hn h7
  have hn0 : n ≠ 0 := hn.ne'
  have h1 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hodd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with e | e
      · exact absurd e hp2
      · exact e
    have hx : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd]; simp
    omega
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by rw [← h7]; exact h1.trans h2
  have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at h4
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R1.H3 := OMA.aux_main
