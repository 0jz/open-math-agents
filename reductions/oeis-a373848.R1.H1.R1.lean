import OMAReductions.R_oeis_a373848_R1

/-!
Split the semiprime case into two odd primes and a restricted case with
smaller prime 2. For the latter, each nonzero primorial-base digit forces a
prime power to divide the claimed value `q + 2`.
-/

-- Credit: @woud420

namespace OMA.R_oeis_a373848_R1_H1_R1

open OMA.S_oeis_a373848

theorem pbe_two_mul (q : ℕ) (hq : 5 ≤ q) :
    pbe (2*q) = 3^(q%3) * (5^((q/3)%5) * go ((q/3)/5) 3) := by
  have htwo : 2*q = (2*q-1)+1 := by omega
  have hq' : q = (q-1)+1 := by omega
  have hdiv : q/3 = (q/3-1)+1 := by omega
  rw [pbe, htwo, go]
  simp only [Nat.nth_prime_zero_eq_two]
  have hmod : ((2*q-1)+1)%2 = 0 := by omega
  have hquot : ((2*q-1)+1)/2 = q := by omega
  rw [hmod, hquot]
  simp only [pow_zero, one_mul]
  rw [hq', go]
  simp only [Nat.reduceAdd, Nat.nth_prime_one_eq_three]
  have e : (q-1)+1=q := by omega
  rw [e, hdiv, go]
  simp only [Nat.reduceAdd, Nat.nth_prime_two_eq_five]

theorem two_prime_residue (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q)
    (h : pbe (2*q) = 2+q) : q%15 = 1 ∨ q%15 = 13 := by
  have hq3 : q%3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  have hq5 : q%5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  have h3 : 3 ∣ 2+q := by
    rw [← h, pbe_two_mul q (by omega)]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  have hm3 : q%3 = 1 := by
    have hr := Nat.mod_lt q (by decide : 0 < 3)
    omega
  by_contra hn
  have hpow : 0 < (q/3)%5 := by omega
  have h5 : 5 ∣ 2+q := by
    rw [← h, pbe_two_mul q (by omega)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _) _
  omega

theorem two_prime_residue_strong (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q)
    (h : pbe (2*q) = 2+q) : q%15 = 1 ∨ 625 ∣ 2+q := by
  rcases two_prime_residue q hq h7 h with h1 | h13
  · exact Or.inl h1
  · right
    have hdigit : (q/3)%5 = 4 := by omega
    rw [← h, pbe_two_mul q (by omega), hdigit]
    norm_num
    exact dvd_mul_of_dvd_right (dvd_mul_right 625 _) _

theorem pbe_two_mul_three_digits (q : ℕ) (hq : 15 ≤ q) :
    pbe (2*q) = 3^(q%3) * (5^((q/3)%5) *
      (7^((q/15)%7) * go ((q/15)/7) 4)) := by
  rw [pbe_two_mul q (by omega)]
  have hd : q/3/5 = q/15 := by omega
  rw [hd]
  have hp : q/15 = (q/15-1)+1 := by omega
  rw [hp, go]
  simp only [Nat.reduceAdd, Nat.nth_prime_three_eq_seven]

theorem two_prime_three_digits (q : ℕ) (hq : q.Prime) (h17 : 17 ≤ q)
    (h : pbe (2*q) = 2+q) :
    q%105 = 1 ∨ 625 ∣ 2+q ∨ 2401 ∣ 2+q := by
  rcases two_prime_residue_strong q hq (by omega) h with h1 | h625
  · by_cases h105 : q%105 = 1
    · exact Or.inl h105
    · have h7 : 7 ∣ 2+q := by
        rw [← h, pbe_two_mul_three_digits q (by omega)]
        have he : 0 < (q/15)%7 := by omega
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (dvd_pow_self 7 (by omega)) _) _) _
      have hdigit : (q/15)%7 = 4 := by omega
      right; right
      rw [← h, pbe_two_mul_three_digits q (by omega), hdigit]
      norm_num
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right 2401 _) _) _
  · exact Or.inr (Or.inl h625)

theorem pbe_two_mul_four_digits (q : ℕ) (hq : 105 ≤ q) :
    pbe (2*q) = 3^(q%3) * (5^((q/3)%5) *
      (7^((q/15)%7) * (11^((q/105)%11) * go ((q/105)/11) 5))) := by
  rw [pbe_two_mul_three_digits q (by omega)]
  have hd : q/15/7 = q/105 := by omega
  rw [hd]
  have hp : q/105 = (q/105-1)+1 := by omega
  rw [hp, go]
  simp only [Nat.reduceAdd, Nat.nth_prime_four_eq_eleven]

theorem two_prime_four_digits (q : ℕ) (hq : q.Prime) (h17 : 17 ≤ q)
    (h : pbe (2*q) = 2+q) :
    q%1155 = 1 ∨ 625 ∣ 2+q ∨ 2401 ∣ 2+q ∨ 161051 ∣ 2+q := by
  rcases two_prime_three_digits q hq h17 h with h1 | h625 | h2401
  · by_cases h1155 : q%1155 = 1
    · exact Or.inl h1155
    · have h105 : 105 ≤ q := by omega
      have h11 : 11 ∣ 2+q := by
        rw [← h, pbe_two_mul_four_digits q h105]
        have he : 0 < (q/105)%11 := by omega
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (dvd_pow_self 11 (by omega)) _) _) _) _
      have hdigit : (q/105)%11 = 5 := by omega
      right; right; right
      rw [← h, pbe_two_mul_four_digits q h105, hdigit]
      norm_num
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_right 161051 _) _) _) _
  · exact Or.inr (Or.inl h625)
  · exact Or.inr (Or.inr (Or.inl h2401))

theorem pbe_two_mul_five_digits (q : ℕ) (hq : 1155 ≤ q) :
    pbe (2*q) = 3^(q%3) * (5^((q/3)%5) *
      (7^((q/15)%7) * (11^((q/105)%11) *
        (13^((q/1155)%13) * go ((q/1155)/13) 6)))) := by
  rw [pbe_two_mul_four_digits q (by omega)]
  have hd : q/105/11 = q/1155 := by omega
  rw [hd]
  have hp : q/1155 = (q/1155-1)+1 := by omega
  rw [hp, go]
  have h13 : Nat.nth Nat.Prime 5 = 13 := by
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    simpa [hc] using (Nat.nth_count (by norm_num : Nat.Prime 13))
  norm_num [h13]

theorem two_prime_five_digits (q : ℕ) (hq : q.Prime) (h17 : 17 ≤ q)
    (h : pbe (2*q) = 2+q) :
    q%15015 = 1 ∨ 625 ∣ 2+q ∨ 2401 ∣ 2+q ∨ 161051 ∣ 2+q ∨ 815730721 ∣ 2+q := by
  rcases two_prime_four_digits q hq h17 h with h1 | h625 | h2401 | h161051
  · by_cases h15015 : q%15015 = 1
    · exact Or.inl h15015
    · have h1155 : 1155 ≤ q := by omega
      have h13 : 13 ∣ 2+q := by
        rw [← h, pbe_two_mul_five_digits q h1155]
        have he : 0 < (q/1155)%13 := by omega
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 13 (by omega)) _) _) _) _) _
      have hdigit : (q/1155)%13 = 8 := by omega
      right; right; right; right
      rw [← h, pbe_two_mul_five_digits q h1155, hdigit]
      norm_num
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (dvd_mul_right 815730721 _) _) _) _) _
  · exact Or.inr (Or.inl h625)
  · exact Or.inr (Or.inr (Or.inl h2401))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h161051)))


def H1 : Prop := ∀ small large : ℕ, small.Prime → large.Prime → 3 ≤ small → small < large →
  pbe (small * large) ≠ small + large

def H2 : Prop := ∀ q : ℕ, q.Prime → 17 ≤ q →
  (q % 15015 = 1 ∨ 625 ∣ 2+q ∨ 2401 ∣ 2+q ∨ 161051 ∣ 2+q ∨ 815730721 ∣ 2+q) →
  pbe (2*q) ≠ 2+q

theorem main : H1 → H2 → OMA.R_oeis_a373848_R1.H1 := by
  intro hodd htwo small large hs hl hlt hEq
  by_cases hsmall : small = 2
  · subst small
    by_cases hlarge : 17 ≤ large
    · exact (htwo large hl hlarge (two_prime_five_digits large hl hlarge hEq) hEq).elim
    · interval_cases large <;> norm_num [pbe, go] at *
  · exact (hodd small large hs hl (by have := hs.two_le; omega) hlt hEq).elim

end OMA.R_oeis_a373848_R1_H1_R1
