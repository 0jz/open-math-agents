import OMAStatements.S_mo_83880

open OMA.S_mo_83880

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  intro a b c
  unfold latticeTest
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  by_cases hdet : det a b ≠ 0
  · rw [if_pos hdet]
    constructor
    · rintro ⟨x, y, h1, h2⟩
      refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
      · unfold det; rw [← h1, ← h2]; ring
      · unfold det; rw [← h1, ← h2]; ring
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, mul_left_cancel₀ hdet ?_, mul_left_cancel₀ hdet ?_⟩
      · calc det a b * (x * a.1 + y * b.1)
            = (det a b * x) * a.1 + (det a b * y) * b.1 := by ring
          _ = det c b * a.1 + det a c * b.1 := by rw [← hx, ← hy]
          _ = det a b * c.1 := by unfold det; ring
      · calc det a b * (x * a.2 + y * b.2)
            = (det a b * x) * a.2 + (det a b * y) * b.2 := by ring
          _ = det c b * a.2 + det a c * b.2 := by rw [← hx, ← hy]
          _ = det a b * c.2 := by unfold det; ring
  · rw [if_neg hdet]
    push_neg at hdet
    by_cases h1 : a.1 ≠ 0 ∨ b.1 ≠ 0
    · rw [if_pos h1]
      constructor
      · rintro ⟨x, y, hc1, hc2⟩
        refine ⟨?_, ?_, ?_⟩
        · calc det a c = y * det a b := by unfold det; rw [← hc1, ← hc2]; ring
            _ = 0 := by rw [hdet, mul_zero]
        · calc det b c = -x * det a b := by unfold det; rw [← hc1, ← hc2]; ring
            _ = 0 := by rw [hdet, mul_zero]
        · rw [← hc1]
          exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a.1 b.1) x)
            (dvd_mul_of_dvd_right (Int.gcd_dvd_right a.1 b.1) y)
      · rintro ⟨hac, hbc, k, hk⟩
        refine ⟨Int.gcdA a.1 b.1 * k, Int.gcdB a.1 b.1 * k, ?_, ?_⟩
        · calc Int.gcdA a.1 b.1 * k * a.1 + Int.gcdB a.1 b.1 * k * b.1
              = (a.1 * Int.gcdA a.1 b.1 + b.1 * Int.gcdB a.1 b.1) * k := by ring
            _ = (Int.gcd a.1 b.1 : ℤ) * k := by rw [← Int.gcd_eq_gcd_ab]
            _ = c.1 := hk.symm
        · have hc1 : Int.gcdA a.1 b.1 * k * a.1 + Int.gcdB a.1 b.1 * k * b.1 = c.1 := by
            calc Int.gcdA a.1 b.1 * k * a.1 + Int.gcdB a.1 b.1 * k * b.1
                = (a.1 * Int.gcdA a.1 b.1 + b.1 * Int.gcdB a.1 b.1) * k := by ring
              _ = (Int.gcd a.1 b.1 : ℤ) * k := by rw [← Int.gcd_eq_gcd_ab]
              _ = c.1 := hk.symm
          have hab : a.1 * b.2 = a.2 * b.1 := sub_eq_zero.mp hdet
          have hac' : a.1 * c.2 = a.2 * c.1 := sub_eq_zero.mp hac
          have hbc' : b.1 * c.2 = b.2 * c.1 := sub_eq_zero.mp hbc
          rcases h1 with ha1 | hb1
          · apply mul_left_cancel₀ ha1
            calc a.1 * (Int.gcdA a.1 b.1 * k * a.2 + Int.gcdB a.1 b.1 * k * b.2)
                = Int.gcdA a.1 b.1 * k * a.1 * a.2 + Int.gcdB a.1 b.1 * k * (a.1 * b.2) := by ring
              _ = Int.gcdA a.1 b.1 * k * a.1 * a.2 + Int.gcdB a.1 b.1 * k * (a.2 * b.1) := by rw [hab]
              _ = (Int.gcdA a.1 b.1 * k * a.1 + Int.gcdB a.1 b.1 * k * b.1) * a.2 := by ring
              _ = c.1 * a.2 := by rw [hc1]
              _ = a.1 * c.2 := by linarith
          · apply mul_left_cancel₀ hb1
            calc b.1 * (Int.gcdA a.1 b.1 * k * a.2 + Int.gcdB a.1 b.1 * k * b.2)
                = Int.gcdA a.1 b.1 * k * (a.2 * b.1) + Int.gcdB a.1 b.1 * k * b.1 * b.2 := by ring
              _ = Int.gcdA a.1 b.1 * k * (a.1 * b.2) + Int.gcdB a.1 b.1 * k * b.1 * b.2 := by rw [← hab]
              _ = (Int.gcdA a.1 b.1 * k * a.1 + Int.gcdB a.1 b.1 * k * b.1) * b.2 := by ring
              _ = c.1 * b.2 := by rw [hc1]
              _ = b.1 * c.2 := by linarith
    · rw [if_neg h1]
      push_neg at h1
      obtain ⟨ha1, hb1⟩ := h1
      by_cases h2 : a.2 ≠ 0 ∨ b.2 ≠ 0
      · rw [if_pos h2]
        constructor
        · rintro ⟨x, y, hc1, hc2⟩
          refine ⟨?_, ?_⟩
          · rw [← hc1, ha1, hb1]; ring
          · rw [← hc2]
            exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a.2 b.2) x)
              (dvd_mul_of_dvd_right (Int.gcd_dvd_right a.2 b.2) y)
        · rintro ⟨hc1, k, hk⟩
          refine ⟨Int.gcdA a.2 b.2 * k, Int.gcdB a.2 b.2 * k, ?_, ?_⟩
          · rw [ha1, hb1, hc1]; ring
          · calc Int.gcdA a.2 b.2 * k * a.2 + Int.gcdB a.2 b.2 * k * b.2
                = (a.2 * Int.gcdA a.2 b.2 + b.2 * Int.gcdB a.2 b.2) * k := by ring
              _ = (Int.gcd a.2 b.2 : ℤ) * k := by rw [← Int.gcd_eq_gcd_ab]
              _ = c.2 := hk.symm
      · rw [if_neg h2]
        push_neg at h2
        obtain ⟨ha2, hb2⟩ := h2
        constructor
        · rintro ⟨x, y, hc1, hc2⟩
          exact ⟨by rw [← hc1, ha1, hb1]; ring, by rw [← hc2, ha2, hb2]; ring⟩
        · rintro ⟨hc1, hc2⟩
          exact ⟨0, 0, by simp [hc1], by simp [hc2]⟩
