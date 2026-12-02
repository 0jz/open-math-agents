import OMAReductions.R_Erdos396_erdos_396_R35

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

theorem OMA.aux_f_id (k n : ℕ) (hkn : k < n) :
    ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) =
      n.centralBinom * (n.descFactorial (k + 1)) := by
  have h1 := Nat.factorial_mul_descFactorial (n := n + k + 1) (k := k + 1) (by omega)
  have h2 := Nat.factorial_mul_descFactorial (n := n) (k := k + 1) (by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n + k + 1) (by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  have e1 : n + k + 1 - (k + 1) = n := by omega
  have e2 : 2 * n - (n + k + 1) = n - (k + 1) := by omega
  have e3 : 2 * n - n = n := by omega
  rw [e1] at h1
  rw [e2] at h3
  rw [e3, ← Nat.centralBinom_eq_two_mul_choose] at h4
  have hpos : 0 < n.factorial * (n - (k + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (2 * n).choose (n + k + 1) * (n + k + 1).descFactorial (k + 1) *
        (n.factorial * (n - (k + 1)).factorial)
      = (2 * n).choose (n + k + 1) * (n.factorial * (n + k + 1).descFactorial (k + 1)) *
        (n - (k + 1)).factorial := by ring
    _ = (2 * n).choose (n + k + 1) * (n + k + 1).factorial * (n - (k + 1)).factorial := by rw [h1]
    _ = (2 * n).factorial := h3
    _ = n.centralBinom * n.factorial * n.factorial := h4.symm
    _ = n.centralBinom * n.factorial * ((n - (k + 1)).factorial * n.descFactorial (k + 1)) := by
        rw [h2]
    _ = n.centralBinom * n.descFactorial (k + 1) * (n.factorial * (n - (k + 1)).factorial) := by
        ring

theorem OMA.aux_main : ∀ k n : ℕ, k < n →
    ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) =
      n.centralBinom * (n.descFactorial (k + 1)) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n.descFactorial (k + 1)) ^ 2 ∣
        ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1))) ∧
    (∀ p : ℕ, p.Prime → 2 * k + 1 < p → p ∣ n.descFactorial (k + 1) →
      ¬ p ∣ (n + k + 1).descFactorial (k + 1) ∧
      (n.descFactorial (k + 1) ∣ n.centralBinom → p ^ 2 ∣ (2 * n).choose (n + k + 1))) := by
  intro k n hkn
  have hid := OMA.aux_f_id k n hkn
  have hdpos : n.descFactorial (k + 1) ≠ 0 := by
    have := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ n < k + 1)
    exact this
  refine ⟨hid, ?_, ?_⟩
  · rw [hid, sq, mul_dvd_mul_iff_right hdpos]
  · intro p hp hbig hd
    have hno := OMA.aux_no_dvd_upper p k n (n + k + 1) rfl hkn hp hbig hd
    refine ⟨hno, fun hdvd => ?_⟩
    have h1 : p * p ∣ n.centralBinom * n.descFactorial (k + 1) :=
      Nat.mul_dvd_mul (hd.trans hdvd) hd
    rw [← hid, ← sq] at h1
    exact Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hno)) h1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R35.H1 := OMA.aux_main
