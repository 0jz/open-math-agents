import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2

theorem OMA.aux_main : ∀ (C a : ℕ) (S : Finset ℕ), Odd C → (7*43).Coprime C →
    let b := 2^a * (7^3*C)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    (∀ p ∈ S, p.Prime) →
    u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p → 43 ∈ S := by
  intro C a S hC hcop b u hS heq
  have p7 : Nat.Prime 7 := by norm_num
  have p43 : Nat.Prime 43 := by norm_num
  have hC0 : C ≠ 0 := fun h => by rw [h] at hC; exact absurd hC (by decide)
  have hp0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hb0 : b ≠ 0 := mul_ne_zero hp0 (mul_ne_zero (by norm_num) hC0)
  have h7C : ¬ 7 ∣ C :=
    (Nat.Prime.coprime_iff_not_dvd p7).mp (Nat.Coprime.coprime_dvd_left (dvd_mul_right 7 43) hcop)
  have h43C : ¬ 43 ∣ C :=
    (Nat.Prime.coprime_iff_not_dvd p43).mp (Nat.Coprime.coprime_dvd_left (dvd_mul_left 43 7) hcop)
  have hf7 : b.factorization 7 = 3 := by
    show (2^a * (7^3*C)).factorization 7 = 3
    rw [Nat.factorization_mul hp0 (mul_ne_zero (by norm_num) hC0),
      Nat.factorization_mul (by norm_num) hC0, Nat.factorization_pow, Nat.factorization_pow,
      Nat.prime_two.factorization, p7.factorization]
    simp [Finsupp.single_apply, Nat.factorization_eq_zero_of_not_dvd h7C]
  have h7mem : 7 ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨p7,
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 7 (by norm_num)) C) (2^a), hb0⟩
  have h43t : 43 ∣ 1 + 7 ^ b.factorization 7 := by rw [hf7]; norm_num
  have h43u : 43 ∣ u := h43t.trans (Finset.dvd_prod_of_mem _ h7mem)
  have h1 : 43 ∣ (2*b) * ∏ p ∈ S, p := by rw [← heq]; exact Dvd.dvd.mul_right h43u _
  have n2 : ¬ 43 ∣ 2 := by norm_num
  have n7 : ¬ 43 ∣ 7 := by norm_num
  rcases (Nat.Prime.dvd_mul p43).mp h1 with h | h
  · exfalso
    rcases (Nat.Prime.dvd_mul p43).mp h with h | h
    · exact n2 h
    · rcases (Nat.Prime.dvd_mul p43).mp h with h | h
      · exact n2 (p43.dvd_of_dvd_pow h)
      · rcases (Nat.Prime.dvd_mul p43).mp h with h | h
        · exact n7 (p43.dvd_of_dvd_pow h)
        · exact h43C h
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp p43) _).mp h
    have := (Nat.prime_dvd_prime_iff_eq p43 (hS p hp)).mp hd
    rw [this]; exact hp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2.H1 := OMA.aux_main
