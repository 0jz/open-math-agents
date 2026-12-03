import OMAStatements.S_mo_283066
import Mathlib

namespace OMA.W278

open OMA.S_mo_283066 in
theorem score_le (n p q : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hn : p * q ≤ n) :
    score p q ≤ largest n := by
  have h1 : p ≤ n.sqrt := by
    rw [Nat.le_sqrt]
    exact le_trans (Nat.mul_le_mul_left p hpq) hn
  have h2 : q ≤ n / p := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [mul_comm]; exact hn
  have h3 : score p q ≤ score p (n / p) := by
    unfold score
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 (Nat.sub_le_sub_right h2 1))
  refine le_trans h3 ?_
  unfold largest
  exact Finset.le_sup (f := fun p => score p (n / p)) (Finset.mem_Icc.mpr ⟨hp, h1⟩)

open OMA.S_mo_283066 in
theorem core (n a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (han : a ≤ n) (hca : c < a) (hda : d < a) (h : a * b = c * d) :
    a * b ≤ largest n := by
  obtain ⟨g, y, z, hg, rfl, rfl, hcop⟩ :
      ∃ g y z : ℕ, 0 < g ∧ a = g * y ∧ c = g * z ∧ Nat.Coprime y z := by
    refine ⟨Nat.gcd a c, a / Nat.gcd a c, c / Nat.gcd a c, Nat.gcd_pos_of_pos_left c ha, ?_, ?_, ?_⟩
    · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)).symm
    · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)).symm
    · exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left c ha)
  have h' : y * b = z * d := by
    have : g * (y * b) = g * (z * d) := by rw [← mul_assoc, ← mul_assoc]; exact h
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hyd : y ∣ d := by
    have : y ∣ z * d := ⟨b, h'.symm⟩
    exact hcop.dvd_of_dvd_mul_left this
  obtain ⟨w, rfl⟩ := hyd
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; simp at ha
    · exact h0
  have hbz : b = z * w := by
    have : y * b = y * (z * w) := by rw [h']; ring
    exact Nat.eq_of_mul_eq_mul_left hy this
  subst hbz
  have hzy : z < y := Nat.lt_of_mul_lt_mul_left hca
  have hwg : w < g := by
    have : y * w < y * g := by rw [mul_comm y g]; exact hda
    exact Nat.lt_of_mul_lt_mul_left this
  have hz : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · subst h0; simp at hc
    · exact h0
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at hd
    · exact h0
  have hb1 : z * w ≤ (y - 1) * (g - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hmain : g * y * (z * w) ≤ g * y * ((y - 1) * (g - 1)) := Nat.mul_le_mul_left _ hb1
  rcases le_total g y with hgy | hgy
  · have := score_le n g y (by omega) hgy han
    refine le_trans hmain (le_trans (le_of_eq ?_) this)
    unfold score; ring
  · have := score_le n y g (by omega) hgy (by rw [mul_comm]; exact han)
    refine le_trans hmain (le_trans (le_of_eq ?_) this)
    unfold score; ring

open OMA.S_mo_283066 in
theorem key (n a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (han : a ≤ n) (hbn : b ≤ n) (hcn : c ≤ n) (hdn : d ≤ n) (h : a * b = c * d)
    (h1 : (a, b) ≠ (c, d)) (h2 : (a, b) ≠ (d, c)) : a * b ≤ largest n := by
  have e1 : ¬ (a = c ∧ b = d) := fun e => h1 (by rw [e.1, e.2])
  have e2 : ¬ (a = d ∧ b = c) := fun e => h2 (by rw [e.1, e.2])
  -- if a = c then b = d, etc.
  have f1 : a ≠ c := by
    rintro rfl
    exact e1 ⟨rfl, Nat.eq_of_mul_eq_mul_left ha h⟩
  have f2 : a ≠ d := by
    rintro rfl
    exact e2 ⟨rfl, Nat.eq_of_mul_eq_mul_left ha (by rw [h, mul_comm])⟩
  have f3 : b ≠ d := by
    rintro rfl
    exact e1 ⟨Nat.eq_of_mul_eq_mul_right hb h, rfl⟩
  have f4 : b ≠ c := by
    rintro rfl
    exact e2 ⟨Nat.eq_of_mul_eq_mul_right hb (by rw [h, mul_comm]), rfl⟩
  by_cases A : c < a ∧ d < a
  · exact core n a b c d ha hb hc hd han A.1 A.2 h
  by_cases B : c < b ∧ d < b
  · have := core n b a c d hb ha hc hd hbn B.1 B.2 (by rw [mul_comm]; exact h)
    rw [mul_comm]; exact this
  by_cases C : a < c ∧ b < c
  · have := core n c d a b hc hd ha hb hcn C.1 C.2 h.symm
    rw [h]; exact this
  by_cases D : a < d ∧ b < d
  · have := core n d c a b hd hc ha hb hdn D.1 D.2 (by rw [h, mul_comm])
    rw [h, mul_comm]; exact this
  exfalso
  -- no strict maximum: impossible
  omega

end OMA.W278

open OMA.S_mo_283066 in
theorem OMA.solution : type_of% @OMA.S_mo_283066.main := by
  intro n
  constructor
  · by_cases hne : (Finset.Icc 2 n.sqrt).Nonempty
    · obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun p => score p (n / p))
      rw [Finset.mem_Icc] at hp
      right
      have hpp : p * p ≤ n := Nat.le_sqrt.mp hp.2
      have hq : p ≤ n / p := by
        rw [Nat.le_div_iff_mul_le (by omega)]; exact hpp
      have hpq : p * (n / p) ≤ n := Nat.mul_div_le n p
      show HasTwoFactorPairs n (largest n)
      have hl : largest n = score p (n / p) := hsup
      rw [hl]
      generalize n / p = q at hq hpq
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
      refine ⟨(p' + 2) * (q' + 2), (p' + 1) * (q' + 1), (p' + 2) * (q' + 1), (p' + 1) * (q' + 2),
        by positivity, by positivity, by positivity, by positivity, hpq, by nlinarith,
        by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
      · unfold score
        rw [show p' + 2 - 1 = p' + 1 from rfl, show q' + 2 - 1 = q' + 1 from rfl]; ring
      · unfold score
        rw [show p' + 2 - 1 = p' + 1 from rfl, show q' + 2 - 1 = q' + 1 from rfl]; ring
      · intro h
        have := (Prod.mk.injEq _ _ _ _ ▸ h : _ ∧ _).1
        nlinarith
      · intro h
        have := (Prod.mk.injEq _ _ _ _ ▸ h : _ ∧ _).1
        nlinarith
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      unfold largest
      rw [hne]; rfl
  · rintro u (rfl | ⟨a, b, c, d, ha, hb, hc, hd, han, hbn, hcn, hdn, h1, h2, h3, h4⟩)
    · exact Nat.zero_le _
    · rw [← h1]
      exact OMA.W278.key n a b c d ha hb hc hd han hbn hcn hdn (h1.trans h2.symm) h3 h4
