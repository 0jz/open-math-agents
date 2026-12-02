import OMAStatements.S_mo_452461
import Mathlib

namespace OMA.W452461

theorem mod4_of_sq (m : ℕ) (hs : IsSquare (-1 : ZMod m)) : m % 4 ≠ 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro h3
  have hm1 : m ≠ 1 := by omega
  have hp : m.minFac.Prime := Nat.minFac_prime hm1
  have hpd : m.minFac ∣ m := Nat.minFac_dvd m
  by_cases hp3 : m.minFac % 4 = 3
  · exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩) hs hp3
  · generalize m.minFac = p at hp hpd hp3
    obtain ⟨q, hq⟩ := hpd
    have hp2 := hp.two_le
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · rw [h] at hq; omega
      · exact h
    have hp1 : p % 4 = 1 := by omega
    have hqm : q < m := by
      rw [hq]
      have : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · rw [h] at hq; omega
        · exact h
      nlinarith
    have hq3 : q % 4 = 3 := by
      have : m % 4 = (p % 4) * (q % 4) % 4 := by rw [hq, Nat.mul_mod]
      rw [hp1, one_mul, Nat.mod_mod] at this
      omega
    exact ih q hqm (ZMod.isSquare_neg_one_of_dvd ⟨p, by rw [hq, mul_comm]⟩ hs) hq3

theorem cast_ne3 (u z : ℤ) (hu0 : 0 < u) (hu : u ∣ z ^ 2 + 1) : (u : ZMod 4) ≠ 3 := by
  have hs : IsSquare (-1 : ZMod u.natAbs) := by
    refine ⟨(z : ZMod u.natAbs), ?_⟩
    have h0 : ((z ^ 2 + 1 : ℤ) : ZMod u.natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [Int.natAbs_of_nonneg hu0.le]
      exact hu
    push_cast at h0
    linear_combination -h0
  have h := mod4_of_sq _ hs
  have hcast : (u : ZMod 4) = ((u.natAbs : ℕ) : ZMod 4) := by
    have e : ((u.natAbs : ℕ) : ℤ) = u := Int.natAbs_of_nonneg hu0.le
    rw [← Int.cast_natCast, e]
  rw [hcast]
  intro h3
  apply h
  have : ((u.natAbs : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by rw [h3]; rfl
  rw [ZMod.natCast_eq_natCast_iff'] at this
  simpa using this

theorem zmod4_fact : ∀ a b c e : ZMod 4, a * b = e ^ 2 + 1 → a + b = c ^ 2 → a ≠ 3 → b ≠ 3 → False := by
  decide

end OMA.W452461

theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  refine ⟨?_, ⟨3 / 2, -1, 1 / 2, by norm_num⟩⟩
  rintro ⟨x, y, z, h⟩
  have huv : (-y) * (y + x ^ 2) = z ^ 2 + 1 := by linear_combination -h
  have hpos : 0 < (-y) * (y + x ^ 2) := by rw [huv]; positivity
  have hsum : 0 ≤ (-y) + (y + x ^ 2) := by ring_nf; positivity
  have hu : 0 < -y := by
    rcases lt_or_ge 0 (-y) with h1 | h1
    · exact h1
    · exfalso
      have : y + x ^ 2 ≤ 0 := by
        by_contra h2; have h2 := lt_of_not_ge h2; nlinarith
      nlinarith
  have hv : 0 < y + x ^ 2 := by
    by_contra h2; have h2 := not_lt.mp h2; nlinarith
  have h1 := OMA.W452461.cast_ne3 (-y) z hu ⟨y + x ^ 2, huv.symm⟩
  have h2 := OMA.W452461.cast_ne3 (y + x ^ 2) z hv ⟨-y, by rw [← huv]; ring⟩
  apply OMA.W452461.zmod4_fact ((-y : ℤ) : ZMod 4) ((y + x ^ 2 : ℤ) : ZMod 4) (x : ZMod 4) (z : ZMod 4)
  · have := congrArg (fun t : ℤ => (t : ZMod 4)) huv
    push_cast at this ⊢
    exact this
  · push_cast; ring
  · exact h1
  · exact h2
