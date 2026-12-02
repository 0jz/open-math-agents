import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R3

theorem OMA.aux_two_pow_odd (m : ℕ) : 2 ^ (2 * m + 1) % 3 = 2 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have e : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    omega

theorem OMA.aux_main : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  classical
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne1 : 1 + a ^ e a ≠ 0 := by omega
    have hne2 : ∏ p ∈ s, (1 + p ^ e p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
    rw [Finset.prod_insert ha, Nat.factorization_mul hne1 hne2, Finsupp.add_apply,
      Finset.filter_insert]
    split_ifs with hc
    · rw [Finset.card_insert_of_notMem (by simp [ha])]
      obtain ⟨h3, m, hm⟩ := hc
      have h1 : a ^ e a % 3 = 2 := by
        rw [hm, Nat.pow_mod, h3]; exact OMA.aux_two_pow_odd m
      have h2 : 3 ^ 1 ∣ 1 + a ^ e a := by norm_num; omega
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne1).mp h2
      omega
    · omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R3.H2 := OMA.aux_main
