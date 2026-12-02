import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2

theorem OMA.aux_three_pow_odd (m : ℕ) : 3 ^ (2 * m + 1) % 4 = 3 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have e : 3 ^ (2 * (k + 1) + 1) = 9 * 3 ^ (2 * k + 1) := by ring
    omega

theorem OMA.aux_main : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e →
    2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e _ _ h4 he
  obtain ⟨m, rfl⟩ := he
  have h1 : p ^ (2 * m + 1) % 4 = 3 := by
    rw [Nat.pow_mod, h4]; exact OMA.aux_three_pow_odd m
  have h2 : 2 ^ 2 ∣ 1 + p ^ (2 * m + 1) := by
    norm_num; omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2.H2 := OMA.aux_main
