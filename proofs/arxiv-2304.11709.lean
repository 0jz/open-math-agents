import OMAStatements.S_arxiv_2304_11709
import Mathlib

lemma OMA.descFact_aux (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (((m + (p - 1)).descFactorial (p - 1) : ℕ) : ZMod p) = if p ∣ m then -1 else 0 := by
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ZMod.wilsons_lemma]
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := m + (p - 1))
    (k := p - 1)
  have hk1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have hk2 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  rw [hk1, hk2, Nat.choose_zero_right, mul_one] at hluc
  have hcast : (((m + (p - 1)).choose (p - 1) : ℕ) : ZMod p) =
      ((((m + (p - 1)) % p).choose (p - 1) : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hluc
  rw [hcast]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have h1 : (p * q + (p - 1)) % p = p - 1 := by rw [Nat.mul_add_mod, hk1]
    rw [h1, Nat.choose_self]; simp
  · have hr : 0 < m % p := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
    have hr2 : m % p < p := Nat.mod_lt _ hp.pos
    have h1 : (m + (p - 1)) % p = m % p - 1 := by
      rw [Nat.add_mod, hk1]
      have h2 : m % p + (p - 1) = (m % p - 1) + p := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.choose_eq_zero_of_lt (by omega)]; simp

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p _ f
  have hp := (Fact.out : p.Prime)
  rw [← ZMod.expand_card]
  ext m
  rw [coeff_expand hp.pos, coeff_neg, coeff_iterate_derivative, nsmul_eq_mul, OMA.descFact_aux]
  unfold OMA.S_arxiv_2304_11709.cartier
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left _ hp.pos, coeff_divX, coeff_contract hp.ne_zero]
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    have h2 : (q + 1) * p = (p * q + (p - 1)) + 1 := by rw [add_assoc, h1]; ring
    rw [h2, coeff_X_mul]; ring
  · simp
