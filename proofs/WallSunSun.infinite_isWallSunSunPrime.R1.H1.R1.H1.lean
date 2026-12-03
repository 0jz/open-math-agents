import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H1 := by
  intro h B
  obtain ⟨n, hB, hn, p, hpn, hp, hdiv⟩ := h B
  refine ⟨n, hB, p, hpn, hp, ?_⟩
  have h2 : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
  have hpos : 0 < n.factorial / 2 := by
    have := Nat.factorial_pos n
    have : 2 ≤ n.factorial := by
      have := Nat.factorial_le hn
      simpa using this
    omega
  obtain ⟨j, hj⟩ : ∃ j, n.factorial / 2 = j + 1 := ⟨n.factorial / 2 - 1, by omega⟩
  have hfac : n.factorial = 2 * (j + 1) := by omega
  have hsplit : Nat.fib n.factorial = Nat.fib (j + 1) * (Nat.fib j + Nat.fib (j + 2)) := by
    rw [hfac, Nat.fib_two_mul]
    congr 1
    have := @Nat.fib_add_two j
    rw [show j + 1 + 1 = j + 2 from rfl]
    omega
  rw [hsplit]
  rw [hj, show j + 1 - 1 = j by omega] at hdiv
  rcases hdiv with hd | hd
  · exact Dvd.dvd.mul_right hd _
  · exact Dvd.dvd.mul_left hd _
