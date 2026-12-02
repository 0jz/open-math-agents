import OMAReductions.R_Erdos396_erdos_396_R21

theorem OMA.aux_prime_dvd_desc (p k n : ℕ) (hp : p.Prime) :
    p ∣ n.descFactorial (k + 1) ↔ ∃ i, i ≤ k ∧ p ∣ n - i := by
  rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp)]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by have := Finset.mem_range.mp hi; omega, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, Finset.mem_range.mpr (by omega), h⟩

theorem OMA.aux_no_dvd_upper (p k n N : ℕ) (hN : N = n + k + 1) (hkn : k < n) (hp : p.Prime)
    (hbig : 2 * k + 1 < p) (hd : p ∣ n.descFactorial (k + 1)) : ¬ p ∣ N.descFactorial (k + 1) := by
  intro h
  obtain ⟨i, hi, h1⟩ := (OMA.aux_prime_dvd_desc p k n hp).mp hd
  obtain ⟨j, hj, h2⟩ := (OMA.aux_prime_dvd_desc p k N hp).mp h
  have h3 : p ∣ (N - j) - (n - i) := Nat.dvd_sub h2 h1
  have e : (N - j) - (n - i) = k + 1 - j + i := by omega
  rw [e] at h3
  have := Nat.le_of_dvd (by omega) h3
  omega

theorem OMA.aux_e_id (n m : ℕ) : ((n + m).descFactorial m) * (n + m).centralBinom =
    2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.succ_mul_centralBinom_succ (n + m)
    have e : n + (m + 1) = (n + m) + 1 := by ring
    rw [e, Nat.succ_descFactorial_succ, Finset.prod_range_succ, pow_succ]
    calc (n + m + 1) * (n + m).descFactorial m * (n + m + 1).centralBinom
        = (n + m).descFactorial m * ((n + m + 1) * (n + m + 1).centralBinom) := by ring
      _ = (n + m).descFactorial m * (2 * (2 * (n + m) + 1) * (n + m).centralBinom) := by rw [h1]
      _ = 2 * (2 * (n + m) + 1) * ((n + m).descFactorial m * (n + m).centralBinom) := by ring
      _ = 2 * (2 * (n + m) + 1) *
          (2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom) := by rw [ih]
      _ = 2 ^ m * 2 * ((∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * (2 * (n + m) + 1)) *
          n.centralBinom := by ring

theorem OMA.aux_main : (∀ m n : ℕ,
    ((n + m).descFactorial m) * (n + m).centralBinom =
      2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 2 * k + 1 < p → p ∣ n.descFactorial (k + 1) →
    Nat.Coprime p ((n + (k + 1)).descFactorial (k + 1))) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 4 * k + 2 < p → p ∣ n.descFactorial (k + 1) →
    Nat.Coprime p (2 ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), (2 * (n + j) + 1))) := by
  refine ⟨fun m n => OMA.aux_e_id n m, ?_, ?_⟩
  · intro k n p hkn hp hbig hd
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    exact OMA.aux_no_dvd_upper p k n _ (by ring) hkn hp hbig hd
  · intro k n p hkn hp hbig hd
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    obtain ⟨i, hi, h1⟩ := (OMA.aux_prime_dvd_desc p k n hp).mp hd
    rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h2
    · have h3 := Nat.Prime.dvd_of_dvd_pow hp h2
      have := Nat.le_of_dvd (by norm_num) h3
      omega
    · obtain ⟨j, hj, h3⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp h2
      have hj' := Finset.mem_range.mp hj
      have h4 : p ∣ 2 * (n - i) := Dvd.dvd.mul_left h1 2
      have h5 : p ∣ (2 * (n + j) + 1) - 2 * (n - i) := Nat.dvd_sub h3 h4
      have e : (2 * (n + j) + 1) - 2 * (n - i) = 2 * j + 2 * i + 1 := by omega
      rw [e] at h5
      have := Nat.le_of_dvd (by omega) h5
      omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R21.H1 := OMA.aux_main
