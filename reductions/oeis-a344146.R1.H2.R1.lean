import OMAReductions.R_oeis_a344146_R1

namespace OMA.R_oeis_a344146_R1_H2_R1

open Polynomial OMA.R_oeis_a344146_R1.InfFam

private theorem degrees_four_five (k : ℕ) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 4 * 5 ^ k ∧
      Irreducible (X ^ (4 * 5 ^ k) + X ^ a + X ^ b + X ^ c + 1 :
        Polynomial (ZMod 2)) := by
  refine OMA.R_oeis_a344146_R1.InfFam.penta_lift (e := 5) (d := 4) (m := 3)
    (a := 3) (b := 2) (c := 1) (t := 5 ^ k)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ (by positivity) ?_
  · have h : cyclotomic 5 (ZMod 2) =
        (X ^ 4 + X ^ 3 + X ^ 2 + X ^ 1 + 1 : Polynomial (ZMod 2)) := by
      rw [show 5 = (5 : ℕ) ^ (0 + 1) by decide,
        cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 5)]
      simp [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
    rw [h]
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 4) (by decide)
    intro p hp hdiv
    have hp2 := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 2 from hdiv)
    have hp_eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst p
    decide
  · intro p hp hdiv
    have hp_eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (hp.dvd_of_dvd_pow hdiv)
    subst p
    decide

private theorem degrees_five (k : ℕ) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 5 * 31^k ∧
      Irreducible (X^(5*31^k) + X^a + X^b + X^c + 1 : (ZMod 2)[X]) := by
  refine penta_lift (e := 31) (m := 1) (a := 3) (b := 2) (c := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    (orderOf_two_pow_sub_one (d := 5) (by decide))
    (pow_pos (by decide) _) ?_
  · let : Fact (Nat.Prime 31) := ⟨by decide⟩
    rw [cyclotomic_prime (ZMod 2) 31]
    refine ⟨1 + X^4 + X^5 + X^6 + X^8 + X^10 + X^13 + X^15 + X^16 + X^17 + X^18 + X^21 + X^22 + X^24 + X^25, ?_⟩
    norm_num [Finset.sum_range_succ]
    ring_nf
    have h3 : (3 : (ZMod 2)[X]) = 1 := by simpa only [map_ofNat, map_one] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (show (3 : ZMod 2) = 1 by decide)
    have h5 : (5 : (ZMod 2)[X]) = 1 := by simpa only [map_ofNat, map_one] using congrArg (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) (show (5 : ZMod 2) = 1 by decide)
    simp only [h3, h5, mul_one]
  · intro q hq hqd
    exact ⟨hq.dvd_of_dvd_pow hqd, hq.not_dvd_one⟩

/-- Degrees without numerical lifting data need an independent construction. -/
def H1 : Prop :=
  ∀ n : ℕ, (5000 < n ∧
  (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) ∧
  (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) ∧
  (¬ ∃ k : ℕ, n = 4 * 5 ^ k) ∧
  (¬ ∃ k : ℕ, n = 5 * 31 ^ k)) →
    (¬ ∃ d t e m : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
  orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])

/-- For liftable degrees it suffices to find a pentanomial at a smaller seed degree. -/
def H2 : Prop :=
  ∀ n : ℕ, (5000 < n ∧
  (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) ∧
  (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) ∧
  (¬ ∃ k : ℕ, n = 4 * 5 ^ k) ∧
  (¬ ∃ k : ℕ, n = 5 * 31 ^ k)) →
    (∃ d t e m : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
  orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) →
    ∃ d t e m a b c : ℕ, (4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
  orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) ∧
      0 < c ∧ c < b ∧ b < a ∧ a < d ∧
      (X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2)

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1.H2 := by
  classical
  intro h1 h2 n hn h6 h8 h9 h10 h11 h12
  by_cases h4 : ∃ k : ℕ, n = 4 * 5 ^ k
  · obtain ⟨k, rfl⟩ := h4
    exact degrees_four_five k
  by_cases h5 : ∃ k : ℕ, n = 5 * 31 ^ k
  · obtain ⟨k, rfl⟩ := h5
    exact degrees_five k
  by_cases hlift : ∃ d t e m : ℕ,
      4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
      orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)
  · obtain ⟨d, t, e, m, a, b, c, hdat, hc, hcb, hba, had, hf⟩ :=
      h2 n ⟨hn, h6, h8, h9, h10, h11, h12, h4, h5⟩ hlift
    obtain ⟨_, ht, rfl, hm, ho, hq⟩ := hdat
    exact penta_lift hc hcb hba had hm hf ho (by omega) hq
  · exact h1 n ⟨hn, h6, h8, h9, h10, h11, h12, h4, h5⟩ hlift

end OMA.R_oeis_a344146_R1_H2_R1
