import OMAStatements.S_mo_72255
import Mathlib

namespace OMA.W72255

open Nat in
theorem key (m : ℕ) :
    (∃ k : ℤ, ((m ! : ℤ) + 1) = (2 * k + 1) * ((m : ℤ) + 1)) ↔ (m + 1).Prime := by
  constructor
  · rintro ⟨k, hk⟩
    have hm : m + 1 ≠ 1 := by
      intro h
      have : m = 0 := by omega
      subst this
      simp at hk
      omega
    rw [Nat.prime_iff_fac_equiv_neg_one hm]
    simp only [Nat.add_sub_cancel]
    have hd : ((m + 1 : ℕ) : ℤ) ∣ ((m ! + 1 : ℕ) : ℤ) := by
      push_cast; exact ⟨2 * k + 1, by rw [hk]; ring⟩
    rw [Int.natCast_dvd_natCast] at hd
    have h0 : ((m ! + 1 : ℕ) : ZMod (m + 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro hp
    have hm : m + 1 ≠ 1 := hp.one_lt.ne'
    have hw := (Nat.prime_iff_fac_equiv_neg_one hm).1 hp
    simp only [Nat.add_sub_cancel] at hw
    have h0 : ((m ! + 1 : ℕ) : ZMod (m + 1)) = 0 := by push_cast; rw [hw]; ring
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
    have hodd : q % 2 = 1 := by
      rcases Nat.lt_or_ge m 2 with h | h
      · have : m = 1 := by have := hp.two_le; omega
        subst this
        simp at hq
        omega
      · have h2 : 2 ∣ m ! := Nat.dvd_factorial (by norm_num) h
        rcases Nat.even_or_odd q with ⟨r, hr⟩ | ho
        · exfalso
          have : 2 ∣ m ! + 1 := by rw [hq, hr]; exact ⟨(m + 1) * r, by ring⟩
          omega
        · exact Nat.odd_iff.1 ho
    obtain ⟨r, hr⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
    refine ⟨(r : ℕ), ?_⟩
    have : ((m ! + 1 : ℕ) : ℤ) = ((m + 1) * (2 * r + 1) : ℕ) := by rw [hq, hr]
    push_cast at this
    rw [this]; ring

end OMA.W72255

theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [← OMA.W72255.key m, OMA.S_mo_72255.P, Real.cos_eq_zero_iff]
  have hG : Real.Gamma ((m + 1 : ℕ) : ℝ) = (Nat.factorial m : ℝ) := by
    push_cast; exact Real.Gamma_nat_eq_factorial m
  rw [hG]
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    push_cast at hk
    have h1 : ((Nat.factorial m : ℝ) + 1) = (2 * k + 1) * ((m : ℝ) + 1) := by
      field_simp at hk
      rw [hk]; ring
    exact_mod_cast h1
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : ((Nat.factorial m : ℝ) + 1) = (2 * k + 1) * ((m : ℝ) + 1) := by exact_mod_cast hk
    push_cast
    rw [h1]
    field_simp
