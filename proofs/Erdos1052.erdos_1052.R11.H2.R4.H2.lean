import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

theorem OMA.aux_p2 (k : ℕ) : 2 ^ (4 * k + 2) % 5 = 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 ^ (4 * (k + 1) + 2) = 16 * 2 ^ (4 * k + 2) := by ring
    omega

theorem OMA.aux_p3 (k : ℕ) : 3 ^ (4 * k + 2) % 5 = 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 3 ^ (4 * (k + 1) + 2) = 81 * 3 ^ (4 * k + 2) := by ring
    omega

theorem OMA.aux_p4 (k : ℕ) : 4 ^ (2 * k + 1) % 5 = 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 4 ^ (2 * (k + 1) + 1) = 16 * 4 ^ (2 * k + 1) := by ring
    omega

theorem OMA.aux_main : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4) →
    ∀ p ∈ n.primeFactors.erase 2,
      (p ^ n.factorization p % 10 = 1 ∨
        p ^ n.factorization p % 10 = 3 ∨
        p ^ n.factorization p % 10 = 7) ∧
      ((p % 5 = 2 ∨ p % 5 = 3) → n.factorization p % 4 ≠ 2) ∧
      (p % 5 = 4 → Even (n.factorization p)) := by
  intro n _ h5 hne p hp
  have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
  have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hx := hne p hpm hp2
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with e | e
    · exact absurd e hp2
    · exact e
  have hx2 : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd]; simp
  have hx5 : p ^ n.factorization p % 5 ≠ 0 := by
    intro h0
    have h1 : 5 ∣ p ^ n.factorization p := Nat.dvd_of_mod_eq_zero h0
    have h2 : 5 ∣ p := Nat.Prime.dvd_of_dvd_pow (by norm_num) h1
    exact h5 (h2.trans (Nat.dvd_of_mem_primeFactors hpm))
  refine ⟨by omega, ?_, ?_⟩
  · intro hc hf
    obtain ⟨k, hk⟩ : ∃ k, n.factorization p = 4 * k + 2 := ⟨n.factorization p / 4, by omega⟩
    apply hx
    rw [hk, Nat.pow_mod]
    rcases hc with e | e
    · rw [e]; exact OMA.aux_p2 k
    · rw [e]; exact OMA.aux_p3 k
  · intro hc
    by_contra hev
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
    apply hx
    rw [hk, Nat.pow_mod, hc]; exact OMA.aux_p4 k

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := OMA.aux_main
