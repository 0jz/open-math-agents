import OMAReductions.R_Erdos396_erdos_396_R27

theorem OMA.aux_prime_dvd_desc (p k n : ℕ) (hp : p.Prime) :
    p ∣ n.descFactorial (k + 1) ↔ ∃ i, i ≤ k ∧ p ∣ n - i := by
  rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp)]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by have := Finset.mem_range.mp hi; omega, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, Finset.mem_range.mpr (by omega), h⟩

theorem OMA.aux_d_two (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (h3 : 2 * n < 3 * p) :
    (p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n) := by
  rw [OMA.aux_prime_dvd_desc p k n hp, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, c, hc⟩
    have hc2 : c < 2 := by
      by_contra hcon
      have : p * 2 ≤ p * c := Nat.mul_le_mul_left p (by omega)
      omega
    have hc1 : c = 1 := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0] at hc; omega
      · omega
    rw [hc1, mul_one] at hc
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨n - p, by omega, ?_⟩
    have : n - (n - p) = p := by omega
    rw [this]

theorem OMA.aux_main : (∀ n p : ℕ, 3 ≤ n → p.Prime → 2 * n < 3 * p → p ≤ n →
    (n.centralBinom).factorization p = 0 ∧ ¬ p ∣ n.centralBinom) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 2 * n < 3 * p →
    (p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n)) ∧
  (∀ k n : ℕ, 3 ≤ n → k < n → 3 * k < n →
    n.descFactorial (k + 1) ∣ n.centralBinom →
    ∀ m ∈ Finset.Icc (n - k) n, ¬ m.Prime) := by
  have part1 : ∀ n p : ℕ, 3 ≤ n → p.Prime → 2 * n < 3 * p → p ≤ n →
      (n.centralBinom).factorization p = 0 ∧ ¬ p ∣ n.centralBinom := by
    intro n p hn hp h3 hpn
    have h0 := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega : 2 < n) hpn h3
    refine ⟨h0, fun hd => ?_⟩
    have := Nat.Prime.factorization_pos_of_dvd hp (Nat.centralBinom_ne_zero n) hd
    omega
  refine ⟨part1, fun k n p hkn hp h3 => OMA.aux_d_two k n p hkn hp h3, ?_⟩
  intro k n hn hkn h3k hdvd m hm hmp
  have hm' := Finset.mem_Icc.mp hm
  have h3 : 2 * n < 3 * m := by omega
  have h1 : m ∣ n.descFactorial (k + 1) := (OMA.aux_d_two k n m hkn hmp h3).mpr hm
  exact (part1 n m hn hmp h3 hm'.2).2 (h1.trans hdvd)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R27.H1 := OMA.aux_main
