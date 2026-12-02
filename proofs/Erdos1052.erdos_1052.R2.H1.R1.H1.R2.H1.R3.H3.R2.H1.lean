import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2

theorem OMA.aux_sq_mod_four (p m : ℕ) (hp : p % 2 = 1) : p ^ (m + m) % 4 = 1 := by
  have h : p ^ 2 % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  rw [← two_mul, pow_mul, Nat.pow_mod, h]
  simp

theorem OMA.aux_main : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have h1 : p ^ e % 4 = 1 := by
    rcases h with ⟨m, rfl⟩ | h
    · exact OMA.aux_sq_mod_four p m hodd
    · rw [Nat.pow_mod, h]; simp
  have hne : 1 + p ^ e ≠ 0 := by omega
  have h2 : 2 ^ 1 ∣ 1 + p ^ e := by norm_num; omega
  have h3 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by norm_num; omega
  have a1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2
  have a2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 :=
    fun hc => h3 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr hc)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2.H1 := OMA.aux_main
