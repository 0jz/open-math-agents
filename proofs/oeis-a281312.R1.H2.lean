import OMAReductions.R_oeis_a281312_R1

/-- A proper factor of `2 ^ p - 1` for every `p < 128` that is not a Mersenne exponent. -/
lemma mersenneFactor_spec : ∀ p < 128, 2 ≤ p →
    p ∉ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ) →
    ∃ f, f ∣ 2 ^ p - 1 ∧ 2 ≤ f ∧ f < 2 ^ p - 1 := by
  intro p hp h2 hL
  refine ⟨List.getD
    [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 23, 3, 7, 3, 179951, 3, 0, 3, 7, 3, 31, 3, 193707721, 3, 7, 3, 228479, 3, 439, 3, 7, 3, 23, 3, 2687, 3, 7, 3, 167, 3, 31, 3, 7, 3, 0, 3, 127, 3, 7, 3, 31, 3, 11447, 3, 7, 3, 7432339208719, 3, 2550183799, 3, 7, 3, 0, 3, 745988807, 3, 7, 3, 3391, 3, 31, 3, 7, 3, 127, 3, 23, 3, 7, 3, 31, 3, 0] p 0, ?_⟩
  revert p
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a281312_R1.H2 := by
  intro p hp
  constructor
  · intro h
    by_contra hL
    have h2 : 2 ≤ p := by
      rcases p with _ | _ | p
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · omega
    obtain ⟨f, hd, hlo, hhi⟩ := mersenneFactor_spec p (by omega) h2 hL
    exact Nat.not_prime_of_dvd_of_lt hd hlo hhi h
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    all_goals exact lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
