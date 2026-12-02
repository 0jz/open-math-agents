import OMAStatements.S_mo_456203
import Mathlib

namespace OMA.W239

lemma den_ne {p : ℕ} [Fact p.Prime] (hp : ¬ IsSquare (-1 : ZMod p)) (t : ZMod p) :
    1 + t ^ 2 ≠ 0 := by
  intro h
  apply hp
  exact ⟨t, by linear_combination (-1 : ZMod p) * h⟩

lemma two_ne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have h2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 this
  exact hp2 h2

noncomputable def circEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp : ¬ IsSquare (-1 : ZMod p)) :
    {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} ≃ Option (ZMod p) where
  toFun x := if 1 + x.1.1 = 0 then none else some (x.1.2 / (1 + x.1.1))
  invFun o := Option.elim o ⟨(-1, 0), by ring⟩ (fun t =>
    ⟨((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)), by
      have := den_ne hp t
      simp only
      field_simp
      ring⟩)
  left_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    simp only at h
    by_cases ha : 1 + a = 0
    · simp only [ha, if_true, Option.elim]
      have ha' : a = -1 := by linear_combination ha
      subst ha'
      have hb : b ^ 2 = 0 := by linear_combination h
      have hb' : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb
      subst hb'
      rfl
    · simp only [ha, if_false, Option.elim]
      have h2 := two_ne (p := p) hp2
      have hd : 1 + (b / (1 + a)) ^ 2 = 2 / (1 + a) := by
        field_simp
        linear_combination h
      apply Subtype.ext
      simp only [hd]
      ext
      · simp only
        field_simp
        linear_combination (-1 : ZMod p) * h
      · simp only
        field_simp
  right_inv := by
    rintro (_ | t)
    · simp [Option.elim]
    · have hd := den_ne hp t
      have h2 := two_ne (p := p) hp2
      have hne : 1 + (1 - t ^ 2) / (1 + t ^ 2) ≠ 0 := by
        rw [show 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) by field_simp; ring]
        exact div_ne_zero h2 hd
      simp only [Option.elim, hne, if_false, Option.some.injEq]
      field_simp
      rw [show 1 + t ^ 2 + (1 - t ^ 2) = 2 by ring, mul_div_cancel_left₀ t h2]

end OMA.W239

theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hp2' hneg
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hp2' (by norm_num)
  have h3 : p % 4 = 3 := by
    by_contra h
    exact hneg (ZMod.exists_sq_eq_neg_one_iff.2 h)
  constructor
  · have := Fact.mk hp2'
    apply ZMod.exists_sq_eq_neg_one_iff.2
    omega
  · rw [Nat.card_congr (OMA.W239.circEquiv hp2 hneg), Nat.card_eq_fintype_card,
      Fintype.card_option, ZMod.card]

