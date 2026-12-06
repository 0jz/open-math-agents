import OMAReductions.R_oeis_a389860_R1_H1_R1

lemma a389860_tot_two_pow_mul {e m : ℕ} (hm : ¬ 2 ∣ m) :
    Nat.totient (2 ^ (e + 1) * m) = 2 ^ e * Nat.totient m := by
  have hc : Nat.Coprime (2 ^ (e + 1)) m :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hm).pow_left _
  rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two]
  simp

lemma a389860_tot_three_pow_mul {e m : ℕ} (hm : ¬ 3 ∣ m) :
    Nat.totient (3 ^ (e + 1) * m) = 3 ^ e * 2 * Nat.totient m := by
  have hc : Nat.Coprime (3 ^ (e + 1)) m :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm).pow_left _
  rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_three]

lemma a389860_no_set (k : ℕ) (hk : k % 8 = 4) (s : Finset ℕ)
    (hs : ∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k)
    (hdiv : ∀ t ∈ s, 4 ∣ t) (t : ℕ) (ht : t ∈ s) : False := by
  have bad : ∀ x : ℕ, 0 < x → x.totient = k → ¬ 4 ∣ x → False := fun x hx hxk h4 =>
    h4 (hdiv x ((hs x).2 ⟨hx, hxk⟩))
  obtain ⟨htpos, htk⟩ := (hs t).1 ht
  have h4t := hdiv t ht
  obtain ⟨a, m, hm2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd htpos.ne' 2 (by decide)
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at htpos
    · exact h
  have hmodd : m % 2 = 1 := by omega
  rcases a with _ | _ | a
  · exfalso
    simp only [pow_zero, one_mul] at h4t
    omega
  · exfalso
    obtain ⟨c, hc⟩ := h4t
    omega
  have hform : Nat.totient (2 ^ (a + 1 + 1) * m) = 2 ^ (a + 1) * Nat.totient m :=
    a389860_tot_two_pow_mul hm2
  rw [hform] at htk
  rcases a with _ | a
  · simp only [zero_add, pow_one] at htk
    by_cases hm1 : m = 1
    · subst hm1
      simp at htk
      omega
    obtain ⟨e, r, hr3, hmr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hmpos.ne' 3 (by decide)
    have hrpos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · simp [h] at hmr; omega
      · exact h
    have hrodd : ¬ 2 ∣ r := fun h => hm2 (hmr ▸ Dvd.dvd.mul_left h _)
    by_cases hr1 : r = 1
    · subst hr1
      rcases e with _ | _ | e
      · simp at hmr; exact hm1 hmr
      · simp at hmr
        subst hmr
        refine bad 5 (by norm_num) ?_ (by decide)
        rw [← htk, Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
      · have h3 : Nat.totient m = 3 ^ (e + 1) * 2 := by
          rw [hmr, mul_one, Nat.totient_prime_pow_succ Nat.prime_three]
        have h7 : Nat.totient (3 ^ (e + 1) * 7) = 3 ^ e * 2 * 6 :=
          by rw [a389860_tot_three_pow_mul (by decide), Nat.totient_prime (by norm_num)]
        refine bad (3 ^ (e + 1) * 7) (by positivity) ?_ ?_
        · rw [h7, ← htk, h3]; ring
        · intro h
          have h2 : 2 ∣ 3 ^ (e + 1) * 7 := (by decide : (2:ℕ) ∣ 4).trans h
          rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h' | h'
          · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h'
            omega
          · omega
    · have hrgt : 2 < r := by
        by_contra hc
        have : r = 1 ∨ r = 2 := by omega
        rcases this with h | h
        · exact hr1 h
        · exact hrodd (by rw [h])
      have hev : Even (Nat.totient r) := Nat.totient_even hrgt
      rcases e with _ | e
      · simp only [pow_zero, one_mul] at hmr
        subst hmr
        have h3 : Nat.totient (3 ^ (0 + 1) * m) = 3 ^ 0 * 2 * Nat.totient m :=
          a389860_tot_three_pow_mul hr3
        refine bad (3 ^ (0 + 1) * m) (by positivity) ?_ ?_
        · rw [h3, ← htk]; ring
        · intro h
          omega
      · exfalso
        have h3 : Nat.totient m = 3 ^ e * 2 * Nat.totient r := by
          rw [hmr]; exact a389860_tot_three_pow_mul hr3
        obtain ⟨w, hw⟩ := hev
        rw [h3, hw] at htk
        have : k = 8 * (3 ^ e * w) := by rw [← htk]; ring
        omega
  · exfalso
    by_cases hm1 : m = 1
    · subst hm1
      rcases a with _ | a
      · exfalso
        refine bad 5 (by norm_num) ?_ (by decide)
        rw [← htk, Nat.totient_prime (by norm_num), Nat.totient_one]; norm_num
      · have : k = 8 * 2 ^ a := by rw [← htk]; simp [pow_succ]; ring
        omega
    · have hmgt : 2 < m := by omega
      obtain ⟨w, hw⟩ := Nat.totient_even hmgt
      have : k = 8 * (2 ^ a * w) := by rw [← htk, hw, pow_succ, pow_succ]; ring
      omega

theorem OMA.solution : OMA.R_oeis_a389860_R1_H1_R1.H2 := by
  intro k hk s hs hne hdiv
  obtain ⟨t, ht⟩ := hne
  exact (a389860_no_set k hk s hs hdiv t ht).elim
