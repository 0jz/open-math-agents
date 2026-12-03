import OMAReductions.R_Green66_green_66_R1_H2_R1
import Mathlib

/-!
Step Green66.green_66.R1.H2.R1.H1: hypothesis H1 of reduction Green66.green_66.R1.H2.R1.

If the natural-number core holds (every eventual window bound `(M - n)^4 ≤ k^4 M` for sums of two
squares `n ≤ M` improves to `10000 (M + 1 - n)^4 ≤ M`), then for every `C > 0`, if eventually every
real window `[X - C X^(1/4), X]` contains a sum of two squares, then eventually every window
`[X - X^(1/4) / 10, X]` does.

Proof. Take a natural `k ≥ C`. For natural `M` beyond the real threshold, the window at `X = M`
gives a sum of two squares `n ≤ M` with `M - n ≤ C M^(1/4)`, so `(M - n)^4 ≤ C^4 M ≤ k^4 M`. The
core then gives `M₁`. For real `X ≥ M₁`, apply it at `M = ⌊X⌋`: the resulting `n ≤ M ≤ X` has
`10000 (M + 1 - n)^4 ≤ M ≤ X`, hence `M + 1 - n ≤ X^(1/4) / 10`, and `X < M + 1` gives
`X - X^(1/4) / 10 ≤ n`.
-/

namespace OMA.Green66R1H2R1H1Proof

/-- `(x ^ (1/4)) ^ 4 = x` for `x ≥ 0`. -/
theorem rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- If `10000 d^4 ≤ x` with `x ≥ 0`, then `d ≤ x^(1/4) / 10`. -/
theorem le_of_pow_four {d x : ℝ} (hx : 0 ≤ x) (h : 10000 * d ^ 4 ≤ x) :
    d ≤ (1 / 10 : ℝ) * x ^ (1 / 4 : ℝ) := by
  have hq : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx _
  by_contra hlt
  rw [not_le] at hlt
  have h1 : x ^ (1 / 4 : ℝ) < 10 * d := by linarith
  have h2 : (x ^ (1 / 4 : ℝ)) ^ 4 < (10 * d) ^ 4 := pow_lt_pow_left₀ h1 hq (by norm_num)
  rw [rpow_quarter_pow_four hx] at h2
  have h3 : (10 * d) ^ 4 = 10000 * d ^ 4 := by ring
  linarith

end OMA.Green66R1H2R1H1Proof

theorem OMA.solution : OMA.R_Green66_green_66_R1_H2_R1.H1 := by
  intro G C hC hev
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have hk1 : 1 ≤ k + 1 := by omega
  have hCk : C ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hprem : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ (k + 1) ^ 4 * M := by
    refine ⟨⌈max X₀ 0⌉₊, fun M hM => ?_⟩
    have hMX : X₀ ≤ (M : ℝ) := le_trans (le_max_left _ _) (Nat.ceil_le.1 hM)
    obtain ⟨n, hn, hn1, hn2⟩ := hX₀ M hMX
    have hnM : n ≤ M := by exact_mod_cast hn2
    refine ⟨n, hn, hnM, ?_⟩
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hd : ((M - n : ℕ) : ℝ) ≤ C * (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Nat.cast_sub hnM]; linarith
    have hd0 : (0 : ℝ) ≤ ((M - n : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : ((M - n : ℕ) : ℝ) ^ 4 ≤ (C * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hd0 hd 4
    rw [mul_pow, OMA.Green66R1H2R1H1Proof.rpow_quarter_pow_four hM0] at h4
    have hC4 : C ^ 4 ≤ ((k + 1 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ hC.le hCk 4
    have h5 : ((M - n : ℕ) : ℝ) ^ 4 ≤ ((k + 1 : ℕ) : ℝ) ^ 4 * M :=
      le_trans h4 (mul_le_mul_of_nonneg_right hC4 hM0)
    exact_mod_cast h5
  obtain ⟨M₁, hM₁⟩ := G (k + 1) hk1 hprem
  rw [Filter.eventually_atTop]
  refine ⟨max (M₁ : ℝ) 0, fun X hX => ?_⟩
  have hX0 : 0 ≤ X := le_trans (le_max_right _ _) hX
  have hM : M₁ ≤ ⌊X⌋₊ := Nat.le_floor (le_trans (le_max_left _ _) hX)
  obtain ⟨n, hn, hnM, hbound⟩ := hM₁ ⌊X⌋₊ hM
  have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hnR : (n : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hnM
  refine ⟨n, hn, Set.mem_Icc.2 ⟨?_, by linarith⟩⟩
  have hlt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hb1 : (10000 : ℝ) * ((⌊X⌋₊ + 1 - n : ℕ) : ℝ) ^ 4 ≤ (⌊X⌋₊ : ℝ) := by
    exact_mod_cast hbound
  have hd := OMA.Green66R1H2R1H1Proof.le_of_pow_four
    (d := ((⌊X⌋₊ + 1 - n : ℕ) : ℝ)) hX0 (by linarith)
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hd
  linarith
