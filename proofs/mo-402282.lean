import OMAStatements.S_mo_402282
import Mathlib

private lemma unitRoots (a : ℚ) (n : ℕ) (hn : 0 < n) (h : a^n = 1) : a = 1 ∨ a = -1 := by
  have ha : |a|^n = 1 := by rw [← abs_pow, h, abs_one]
  have hb : |a| = 1 := by
    apply le_antisymm
    · by_contra! ht
      exact (ne_of_gt (one_lt_pow₀ ht hn.ne')) ha
    · by_contra! ht
      exact (ne_of_lt (pow_lt_one₀ (abs_nonneg a) ht hn.ne')) ha
  rcases le_total 0 a with hp | hp
  · left; simpa [abs_of_nonneg hp] using hb
  · right; rw [abs_of_nonpos hp] at hb; linarith

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn hd x y
  obtain ⟨k, rfl⟩ := hd
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl ⟨hx, unitRoots _ _ hn (by simpa [hx, zero_pow hn.ne'] using h)⟩
    by_cases hy : y = 0
    · exact Or.inr ⟨hy, unitRoots _ _ hn (by simpa [hy, zero_pow hn.ne'] using h)⟩
    exfalso
    have hf : FermatLastTheoremWith ℚ 4 := by
      exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremFour
    apply hf (x^k) (y^k) 1 (pow_ne_zero _ hx) (pow_ne_zero _ hy) one_ne_zero
    simpa [← pow_mul, Nat.mul_comm] using h
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> norm_num [zero_pow hn.ne', pow_mul]
    ring_nf at *
