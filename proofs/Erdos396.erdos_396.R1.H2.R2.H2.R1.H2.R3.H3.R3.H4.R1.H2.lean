import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3_H4_R1

theorem OMA.aux_main : ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  intro n p L hp hn hd
  have hp2 := hp.two_le
  have hsub : Finset.Icc 1 L ⊆ (Finset.Icc 1 (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hdi : p ^ i ∣ n + 1 := (pow_dvd_pow p hi.2).trans hd
    have hpi : 2 ≤ p ^ i := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ i := Nat.pow_le_pow_right (by omega) hi.1
    have hle : p ^ i ≤ n + 1 := Nat.le_of_dvd (by omega) hdi
    have hmod : n % p ^ i = p ^ i - 1 := by
      obtain ⟨c, hc⟩ := hdi
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0] at hc; omega
        · exact h0
      have e : n = (p ^ i - 1) + p ^ i * (c - 1) := by
        have : p ^ i * c = p ^ i * (c - 1) + p ^ i := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hi.1, ?_⟩, by rw [hmod]; omega⟩
    by_contra hcon
    have := Nat.lt_pow_of_log_lt hp.one_lt (not_le.mp hcon)
    omega
  have := Finset.card_le_card hsub
  simpa using this

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3_H4_R1.H2 := OMA.aux_main
