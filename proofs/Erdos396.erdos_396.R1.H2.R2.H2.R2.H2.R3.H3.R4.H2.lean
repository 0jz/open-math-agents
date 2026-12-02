import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4

theorem OMA.aux_main : ∀ p n i : ℕ, p.Prime → i < p → i ≤ n → p ∣ n - i →
    let q := (n - i) / p
    ((Finset.Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  intro p n i hp hip hin hd q
  have hqp : q * p = n - i := Nat.div_mul_cancel hd
  have hn : n = q * p + i := by omega
  apply Finset.card_le_card_of_injOn (fun j => j + 1)
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    have hq := Nat.div_add_mod q (p ^ j)
    have hlt : q % p ^ j < p ^ j := Nat.mod_lt q hpj
    have hlt2 : (q % p ^ j) * p + i < p ^ j * p := by nlinarith
    have e0 : q * p + i = ((q % p ^ j) * p + i) + (p ^ j * p) * (q / p ^ j) := by
      calc q * p + i = (p ^ j * (q / p ^ j) + q % p ^ j) * p + i := by rw [hq]
        _ = _ := by ring
    have e : n % p ^ (j + 1) = (q % p ^ j) * p + i := by
      rw [hn, pow_succ, e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
    have h4 : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
      rw [e, pow_succ]; nlinarith
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, h4⟩
    by_contra hcon
    have h5 := Nat.lt_pow_of_log_lt hp.one_lt (not_le.mp hcon)
    have h6 := Nat.mod_le n (p ^ (j + 1))
    omega
  · intro a _ b _ h
    simpa using h

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4.H2 := OMA.aux_main
