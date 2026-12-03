import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3

theorem OMA.aux_main : ∀ p n : ℕ, p.Prime →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  intro p n hp
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Icc] at hj
  rw [Finset.mem_filter, Finset.mem_Ico]
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  have hlog : Nat.log p (2 * n) ≤ 2 * n := Nat.log_le_self p (2 * n)
  refine ⟨⟨h1, by omega⟩, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h3
  rw [Nat.mod_pow_succ, pow_succ]
  have h4 : p ^ k * p ≤ p ^ k * (2 * (n / p ^ k % p)) := Nat.mul_le_mul_left _ h3
  calc p ^ k * p ≤ p ^ k * (2 * (n / p ^ k % p)) := h4
    _ = 2 * (p ^ k * (n / p ^ k % p)) := by ring
    _ ≤ 2 * (n % p ^ k + p ^ k * (n / p ^ k % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H1 := OMA.aux_main
