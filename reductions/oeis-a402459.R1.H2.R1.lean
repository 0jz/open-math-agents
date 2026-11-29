import OMAReductions.R_oeis_a402459_R1

-- Reduction oeis-a402459.R1.H2.R1 of step oeis-a402459.R1.H2
-- Credit: @steven-khimba

/-!
For prime digit length L, every prime divisor of the ternary repunit is
1 modulo L. Consequently its factor pair forces L to divide the square
root. If the repunit is a prime power, the required factor ratio cannot
occur. The remaining prime-length search uses a root of the form L*y.
-/

namespace OMA.R_oeis_a402459_R1_H2_R1

private theorem twice_add_one (L : ℕ) : 2 * ((3 ^ L - 1) / 2 : ℕ) + 1 = 3 ^ L := by
  obtain ⟨a, ha⟩ := (show Odd (3 : ℕ) by decide).pow (n := L)
  omega

private theorem not_two_dvd {L : ℕ} (hL : Odd L) : ¬ 2 ∣ ((3 ^ L - 1) / 2 : ℕ) := by
  obtain ⟨k, hk⟩ := hL
  have h9 : (3 : ℕ) ^ 2 ≡ 1 [MOD 4] := by decide
  have hb : (3 ^ 2) ^ k ≡ 1 [MOD 4] := by simpa using h9.pow k
  have hc : 3 ^ L % 4 = 3 := by
    have h := hb.mul (Nat.ModEq.refl (3 : ℕ))
    have he : L = 2 * k + 1 := by omega
    rw [he, pow_add, pow_mul, pow_one]
    exact h
  intro hd
  obtain ⟨j, hj⟩ := hd
  have h := twice_add_one L
  omega

private theorem exponent_dvd_prime_sub_one {L p : ℕ} (hL : L.Prime) (hodd : Odd L)
    (hp : p.Prime) (hd : p ∣ ((3 ^ L - 1) / 2 : ℕ)) : L ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact not_two_dvd hodd hd
  have hr : (((3 ^ L - 1) / 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hh := congrArg (fun a : ℕ => (a : ZMod p)) (twice_add_one L)
  push_cast at hh
  have hpow : (3 : ZMod p) ^ L = 1 := by simpa [hr] using hh.symm
  have hz : (3 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hL.ne_zero] at hpow
    exact zero_ne_one hpow
  have ho : (3 : ZMod p) ≠ 1 := by
    intro ho
    have htwo : (2 : ZMod p) = 0 := by linear_combination ho
    have hpdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
    rcases (Nat.dvd_prime Nat.prime_two).mp hpdiv with h | h
    · exact hp.ne_one h
    · exact hp2 h
  rcases (Nat.dvd_prime hL).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact (ho (orderOf_eq_one_iff.mp h)).elim
  · rw [← h]
    exact ZMod.orderOf_dvd_card_sub_one hz

private theorem divisor_cast_eq_one {L : ℕ} (hL : L.Prime) (hodd : Odd L) {d : ℕ}
    (hd : d ∣ ((3 ^ L - 1) / 2 : ℕ)) : (d : ZMod L) = 1 := by
  have hpos : 0 < ((3 ^ L - 1) / 2 : ℕ) := by
    have h := twice_add_one L
    have hpow : 1 < (3 : ℕ) ^ L := one_lt_pow₀ (by decide) hL.ne_zero
    omega
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · simp [h1]
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd h1
    have hpd : p ∣ ((3 ^ L - 1) / 2 : ℕ) := (show p ∣ d from ⟨k, hk⟩).trans hd
    have hkd : k ∣ ((3 ^ L - 1) / 2 : ℕ) := (show k ∣ d from hk ▸ Nat.dvd_mul_left k p).trans hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
    have hklt : k < d := by
      have hkpos : 0 < k := by
        by_contra! hn
        simp [show k = 0 by omega] at hk
        omega
      nlinarith [hp.two_le]
    have hple : 1 ≤ p := hp.one_lt.le
    have hpc : ((p - 1 : ℕ) : ZMod L) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (exponent_dvd_prime_sub_one hL hodd hp hpd)
    rw [Nat.cast_sub hple, Nat.cast_one, sub_eq_zero] at hpc
    rw [hk, Nat.cast_mul, hpc, ih k hklt hkd, one_mul]

private theorem root_dvd_of_prime_length {L d e x : ℕ} (hL : L.Prime) (hodd : Odd L)
    (hprod : d * e = ((3 ^ L - 1) / 2 : ℕ)) (hpair : e = d + 2 * x) : L ∣ x := by
  let : Fact L.Prime := ⟨hL⟩
  have hd : (d : ZMod L) = 1 :=
    divisor_cast_eq_one hL hodd (hprod ▸ Nat.dvd_mul_right d e)
  have he : (e : ZMod L) = 1 :=
    divisor_cast_eq_one hL hodd (hprod ▸ Nat.dvd_mul_left e d)
  have h := congrArg (fun n : ℕ => (n : ZMod L)) hpair
  push_cast at h
  rw [hd, he] at h
  have hz : (2 : ZMod L) * x = 0 := by linear_combination -h
  have ht : (2 : ZMod L) ≠ 0 := by
    intro ht
    rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 L).mp ht) with h | h
    · exact hL.ne_one h
    · subst L
      exact (by decide : ¬ Odd 2) hodd
  exact (ZMod.natCast_eq_zero_iff x L).mp ((mul_eq_zero.mp hz).resolve_left ht)

private theorem no_close_factor_pair_of_prime_power {L p k d e : ℕ}
    (hL : L.Prime) (hgt : 128 < L) (hodd : Odd L) (hp : p.Prime) (hk : 0 < k)
    (hr : ((3 ^ L - 1) / 2 : ℕ) = p ^ k) (hprod : d * e = ((3 ^ L - 1) / 2 : ℕ))
    (hlo : 4 * d < e) (hhi : e < 6 * d) : False := by
  have hpd : p ∣ ((3 ^ L - 1) / 2 : ℕ) := hr ▸ dvd_pow_self p hk.ne'
  have hlp := exponent_dvd_prime_sub_one hL hodd hp hpd
  have hpbig : 6 ≤ p := by
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hle := Nat.le_of_dvd hpos hlp
    omega
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp
    (show d ∣ p ^ k from (hprod.trans hr) ▸ Nat.dvd_mul_right d e)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp
    (show e ∣ p ^ k from (hprod.trans hr) ▸ Nat.dvd_mul_left e d)
  have hab : a < b := by
    by_contra! h
    have he := Nat.pow_le_pow_right hp.pos h
    omega
  have he := Nat.pow_le_pow_right hp.pos (show a + 1 ≤ b by omega)
  rw [pow_succ, ← ha, ← hb] at he
  have hge := Nat.mul_le_mul_left d hpbig
  omega

/-- The composite-length cases. -/
def H1 : Prop :=
  ∀ L d e x : ℕ, 128 < L → ¬ L.Prime → d * e = (3 ^ L - 1) / 2 →
    4 * d < e → e < 6 * d → e = d + 2 * x →
    (Nat.digits 3 (x * x)).length = L → 2 ∈ Nat.digits 3 (x * x)

/-- The prime-length cases that can still have a close factor pair. -/
def H2 : Prop :=
  ∀ L d e y : ℕ, 128 < L → L.Prime →
    (∀ p k : ℕ, p.Prime → 0 < k → (3 ^ L - 1) / 2 ≠ p ^ k) →
    d * e = (3 ^ L - 1) / 2 → 4 * d < e → e < 6 * d → e = d + 2 * (L * y) →
    (Nat.digits 3 ((L * y) * (L * y))).length = L →
    2 ∈ Nat.digits 3 ((L * y) * (L * y))

theorem main : H1 → H2 → OMA.R_oeis_a402459_R1.H2 := by
  intro hComposite hPrime L d e x hL hprod hlo hhi hpair hlen
  by_cases hp : L.Prime
  · have hodd := hp.odd_of_ne_two (by omega)
    by_cases hpow : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ (3 ^ L - 1) / 2 = p ^ k
    · obtain ⟨p, k, hpp, hk, hr⟩ := hpow
      exact (no_close_factor_pair_of_prime_power hp hL hodd hpp hk hr hprod hlo hhi).elim
    · obtain ⟨y, rfl⟩ := root_dvd_of_prime_length hp hodd hprod hpair
      exact hPrime L d e y hL hp (fun p k hpp hk hr => hpow ⟨p, k, hpp, hk, hr⟩)
        hprod hlo hhi hpair hlen
  · exact hComposite L d e x hL hp hprod hlo hhi hpair hlen

end OMA.R_oeis_a402459_R1_H2_R1
