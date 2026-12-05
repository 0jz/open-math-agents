import OMAStatements.S_mo_482338
import Mathlib

/-- Shifting by an integer multiple of pi does not change the absolute value of sin. -/
lemma OMA.aux_abs_sin_shift (y : ℝ) (a : ℤ) :
    |Real.sin (y - a * Real.pi)| = |Real.sin y| := by
  rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Chord inequality: `2 |t| ≤ |sin (π t)|` for `|t| ≤ 1/2`. -/
lemma OMA.aux_sin_lower (t : ℝ) (ht : |t| ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have hpi := Real.pi_pos
  have h1 : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) := by
    apply Real.mul_le_sin
    · positivity
    · nlinarith
  have h2 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  have h3 : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * |t|)| := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, abs_neg]
  rw [h3]
  calc 2 * |t| = 2 / Real.pi * (Real.pi * |t|) := h2.symm
    _ ≤ Real.sin (Real.pi * |t|) := h1
    _ ≤ |Real.sin (Real.pi * |t|)| := le_abs_self _

/-- Part 1: termwise bound at a badly approximable number. -/
lemma OMA.aux_term_bound (x c : ℝ) (hc : 0 < c)
    (H : ∀ (q : ℕ), 0 < q → ∀ a : ℤ, c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|) (n : ℕ) :
    |OMA.S_mo_482338.term x n| ≤ 1 / (2 * c) * (1 / (n : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [OMA.S_mo_482338.term]
  · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : |(n : ℝ) * x - (round ((n : ℝ) * x) : ℤ)| ≤ 1 / 2 := abs_sub_round _
    generalize round ((n : ℝ) * x) = a at ht
    have hH := H n hn a
    have hxa : x - (a : ℝ) / n = ((n : ℝ) * x - a) / n := by field_simp
    rw [hxa, abs_div, abs_of_pos hnr] at hH
    have hc' : c ≤ n * |(n : ℝ) * x - a| := by
      calc c ≤ (n : ℝ) ^ 2 * (|(n : ℝ) * x - a| / n) := hH
        _ = n * |(n : ℝ) * x - a| := by field_simp
    have hs : 2 * |(n : ℝ) * x - a| ≤ |Real.sin (n * Real.pi * x)| := by
      have h := OMA.aux_sin_lower _ ht
      have e : Real.pi * ((n : ℝ) * x - a) = n * Real.pi * x - a * Real.pi := by ring
      rw [e, OMA.aux_abs_sin_shift] at h
      exact h
    have hs2 : 2 * c / n ≤ |Real.sin (n * Real.pi * x)| := by
      refine le_trans ?_ hs
      rw [div_le_iff₀ hnr]
      nlinarith
    unfold OMA.S_mo_482338.term
    rw [abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hnr]
    have hpos : 0 < (n : ℝ) ^ 3 * (2 * c / n) := by positivity
    calc 1 / ((n : ℝ) ^ 3 * |Real.sin (n * Real.pi * x)|)
        ≤ 1 / ((n : ℝ) ^ 3 * (2 * c / n)) := by
          apply one_div_le_one_div_of_le hpos
          exact mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = 1 / (2 * c) * (1 / (n : ℝ) ^ 2) := by field_simp

/-- Part 2: at a Liouville number the terms are unbounded. -/
lemma OMA.aux_term_unbounded (x : ℝ) (hL : Liouville x) (M : ℝ) :
    ∃ B : ℕ, M < |OMA.S_mo_482338.term x B| := by
  have hirr := hL.irrational
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M * Real.pi) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, b, hb1, -, hlt⟩ := hL (k + 4)
  lift b to ℕ using (by omega) with B
  simp only [Int.cast_natCast] at hlt
  have hB1 : 1 < B := by exact_mod_cast hb1
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBpos : (0 : ℝ) < B := by linarith
  refine ⟨B, ?_⟩
  -- sin (B π x) ≠ 0 because x is irrational
  have hsin_ne : Real.sin (B * Real.pi * x) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    have hmx : (m : ℝ) = B * x := by
      apply mul_right_cancel₀ hpi.ne'
      rw [hm]; ring
    apply hirr
    refine ⟨(m : ℚ) / (B : ℚ), ?_⟩
    push_cast
    rw [hmx]
    field_simp
  have hsin_pos : 0 < |Real.sin (B * Real.pi * x)| := abs_pos.mpr hsin_ne
  -- |sin (B π x)| < π B / B^(k+4)
  have hsin_lt : |Real.sin (B * Real.pi * x)| < Real.pi * B * (1 / (B : ℝ) ^ (k + 4)) := by
    have h1 : |Real.sin (B * Real.pi * x)| = |Real.sin (B * Real.pi * x - a * Real.pi)| :=
      (OMA.aux_abs_sin_shift _ a).symm
    have h2 : |Real.sin (B * Real.pi * x - a * Real.pi)| ≤ |(B : ℝ) * Real.pi * x - a * Real.pi| :=
      Real.abs_sin_le_abs
    have h3 : (B : ℝ) * Real.pi * x - a * Real.pi = Real.pi * B * (x - (a : ℝ) / B) := by
      field_simp
    have h4 : |Real.pi * B * (x - (a : ℝ) / B)| = Real.pi * B * |x - (a : ℝ) / B| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi * B)]
    rw [h1]
    refine lt_of_le_of_lt h2 ?_
    rw [h3, h4]
    exact mul_lt_mul_of_pos_left hlt (by positivity)
  have hBk : (0 : ℝ) < (B : ℝ) ^ k := by positivity
  have hkey : (B : ℝ) ^ 3 * |Real.sin (B * Real.pi * x)| < Real.pi / (B : ℝ) ^ k := by
    have h5 : (B : ℝ) ^ 3 * |Real.sin (B * Real.pi * x)|
        < (B : ℝ) ^ 3 * (Real.pi * B * (1 / (B : ℝ) ^ (k + 4))) :=
      mul_lt_mul_of_pos_left hsin_lt (by positivity)
    have h6 : (B : ℝ) ^ 3 * (Real.pi * B * (1 / (B : ℝ) ^ (k + 4))) = Real.pi / (B : ℝ) ^ k := by
      rw [pow_add]
      field_simp
    rw [h6] at h5
    exact h5
  have hterm : |OMA.S_mo_482338.term x B|
      = 1 / ((B : ℝ) ^ 3 * |Real.sin (B * Real.pi * x)|) := by
    unfold OMA.S_mo_482338.term
    rw [abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hBpos]
  have hden : 0 < (B : ℝ) ^ 3 * |Real.sin (B * Real.pi * x)| := by positivity
  have h7 : (B : ℝ) ^ k / Real.pi < 1 / ((B : ℝ) ^ 3 * |Real.sin (B * Real.pi * x)|) := by
    rw [lt_div_iff₀ hden]
    calc (B : ℝ) ^ k / Real.pi * ((B : ℝ) ^ 3 * |Real.sin (B * Real.pi * x)|)
        < (B : ℝ) ^ k / Real.pi * (Real.pi / (B : ℝ) ^ k) :=
          mul_lt_mul_of_pos_left hkey (by positivity)
      _ = 1 := by field_simp
  have h8 : M < (2 : ℝ) ^ k / Real.pi := by
    rw [lt_div_iff₀ hpi]
    exact hk
  have h9 : (2 : ℝ) ^ k / Real.pi ≤ (B : ℝ) ^ k / Real.pi := by
    apply div_le_div_of_nonneg_right _ hpi.le
    exact pow_le_pow_left₀ (by norm_num) hB2 k
  rw [hterm]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, H⟩
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (OMA.aux_term_bound x c hc H) ?_
    exact (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  · intro hL hS
    have htend := hS.tendsto_atTop_zero
    obtain ⟨M, hM⟩ := htend.abs.bddAbove_range
    obtain ⟨B, hB⟩ := OMA.aux_term_unbounded x hL M
    have := hM ⟨B, rfl⟩
    simp only at this
    linarith
