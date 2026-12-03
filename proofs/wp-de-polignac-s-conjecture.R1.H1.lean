import OMAReductions.R_wp_de_polignac_s_conjecture_R1

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn hev
  obtain ⟨k, hk⟩ := hev
  have hk1 : 1 ≤ k := by omega
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨p, hMp, hodd, hp, hpk, hint⟩ := h k hk1 (M + 1)
  refine ⟨p, ⟨hp, ?_, ?_⟩, by omega⟩
  · rw [hk, show k + k = 2 * k by ring]; exact hpk
  · intro q hpq hqn hq
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd with h2 | h2 <;> [omega; exact (by have := hp.two_le; omega)]
    rcases Nat.even_or_odd (q - p) with ⟨j, hj⟩ | hqo
    · exact hint j (by omega) (by omega) (by rw [show p + 2 * j = q by omega]; exact hq)
    · have hqe : Even q := by
        obtain ⟨t, ht⟩ := hqo
        exact ⟨p / 2 + t + 1, by omega⟩
      rcases hq.eq_two_or_odd' with h2 | h2
      · omega
      · exact (Nat.not_even_iff_odd.mpr h2) hqe
