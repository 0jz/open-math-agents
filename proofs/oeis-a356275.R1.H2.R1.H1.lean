import OMAReductions.R_oeis_a356275_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a356275_R1_H2_R1.H1 := by
  intro a ha b hb _ _ _ _ hndvd _ _ hv
  apply hndvd
  have ha0 : a ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0] at hb
    have : 1 < a ^ 7 := Nat.one_lt_pow (by norm_num) (by omega)
    omega
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
  have hpos : 0 < a.factorization p := hp.factorization_pos_of_dvd ha0 hpa
  rw [← Nat.factorization_le_iff_dvd hb0 (pow_ne_zero _ (by omega)), Finsupp.le_def]
  intro q
  have h := hv p q
  rw [hb, Nat.factorization_pow] at h
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul] at h ⊢
  have h' : a.factorization p * b.factorization q ≤
      a.factorization p * (7 * (3 * a + 1).factorization q) := by
    calc a.factorization p * b.factorization q ≤ 7 * a.factorization p * (3 * a + 1).factorization q := h
      _ = a.factorization p * (7 * (3 * a + 1).factorization q) := by ring
  exact Nat.le_of_mul_le_mul_left h' hpos
