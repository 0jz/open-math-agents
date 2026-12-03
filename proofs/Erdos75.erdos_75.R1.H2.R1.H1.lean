import OMAReductions.R_Erdos75_erdos_75_R1_H2_R1

/-! Integer-power bounds imply the required real-power bounds, including precision one. -/

private lemma nat_power_to_rpow (n m k : ℕ) (hk : 1 ≤ k)
    (h : n ^ (k - 1) < m ^ k) :
    (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) < (m : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hcast : (n : ℝ) ^ (k - 1) < (m : ℝ) ^ k := by exact_mod_cast h
  have hr := Real.rpow_lt_rpow (by positivity) hcast
    (by positivity : (0 : ℝ) < 1 / (k : ℝ))
  rw [← Real.rpow_natCast (n : ℝ) (k - 1),
    ← Real.rpow_natCast (m : ℝ) k,
    ← Real.rpow_mul (Nat.cast_nonneg n),
    ← Real.rpow_mul (Nat.cast_nonneg m)] at hr
  have he : ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 1 - 1 / (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    field_simp
  have he' : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
  simpa only [he, he', Real.rpow_one] using hr

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1_H2_R1.H1 := by
  rintro ⟨V, G, hχ, hV, h⟩
  refine ⟨V, G, hχ, hV, ?_⟩
  intro k hk
  by_cases hk1 : k = 1
  · subst k
    obtain ⟨N, hN⟩ := h 2 (by omega)
    filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
    intro S hS
    obtain ⟨I, hIS, hI, hi⟩ :=
      hN n ((le_max_left N 2).trans hn) S hS
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hcard : 1 < I.card := by
      by_contra! hcard
      have hsq : I.card ^ 2 ≤ 1 := by
        simpa only [one_pow] using Nat.pow_le_pow_left hcard 2
      norm_num at hi
      omega
    refine ⟨I, hIS, hI, ?_⟩
    simpa using (show (1 : ℝ) < I.card by exact_mod_cast hcard)
  · obtain ⟨N, hN⟩ := h k (by omega)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    intro S hS
    obtain ⟨I, hIS, hI, hi⟩ := hN n hn S hS
    exact ⟨I, hIS, hI, nat_power_to_rpow n I.card k hk hi⟩
