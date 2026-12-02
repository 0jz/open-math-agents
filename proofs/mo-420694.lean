import OMAStatements.S_mo_420694
import Mathlib

namespace OMA.P420694

theorem sin_sq_shift (x : ℝ) (k : ℤ) : Real.sin (x + k * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_int_mul_pi]
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow]; ring
  · rw [h.neg_one_zpow]; ring

theorem val_eq (m j : ℕ) :
    Real.sin (((-((m + j : ℕ) : ℤ)) : ℤ) : ℝ) ^ 2 / (2 : ℝ) ^ (-((m + j : ℕ) : ℤ)) =
      (Real.sin (((m + j : ℕ)) : ℝ) ^ 2 * 2 ^ j) * 2 ^ m := by
  rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
  push_cast
  rw [Real.sin_neg, neg_sq, pow_add]
  ring

theorem mem_of (m j : ℕ) (h1 : 1 / 2 ≤ Real.sin (((m + j : ℕ)) : ℝ) ^ 2 * 2 ^ j)
    (h2 : Real.sin (((m + j : ℕ)) : ℝ) ^ 2 * 2 ^ j ≤ 1) :
    (Real.sin (((m + j : ℕ)) : ℝ) ^ 2 * 2 ^ j) * 2 ^ m ∈
      (Set.range (fun n : ℤ => Real.sin (n : ℝ) ^ 2 / (2 : ℝ) ^ n) ∩
        Set.Icc (1 / (2 : ℝ) ^ (-(m : ℤ) + 1)) (1 / (2 : ℝ) ^ (-(m : ℤ)))) := by
  refine ⟨⟨-((m + j : ℕ) : ℤ), val_eq m j⟩, ?_, ?_⟩
  · rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    rw [show (1 : ℝ) / ((2 ^ m)⁻¹ * 2 ^ (1 : ℤ)) = 2 ^ m / 2 by
      rw [zpow_one]; field_simp]
    nlinarith
  · rw [zpow_neg, zpow_natCast, one_div, inv_inv]
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith

theorem five_le (a b c d e : ℝ) (P : ℝ) (hP : 0 < P) (S : Set ℝ)
    (ha : a * P ∈ S) (hb : b * P ∈ S) (hc : c * P ∈ S) (hd : d * P ∈ S) (he : e * P ∈ S)
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) : 5 ≤ S.encard := by
  have hsub : ({a * P, b * P, c * P, d * P, e * P} : Set ℝ) ⊆ S := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  refine le_trans (le_of_eq ?_) (Set.encard_le_encard hsub)
  have l1 : a * P < b * P := mul_lt_mul_of_pos_right h1 hP
  have l2 : b * P < c * P := mul_lt_mul_of_pos_right h2 hP
  have l3 : c * P < d * P := mul_lt_mul_of_pos_right h3 hP
  have l4 : d * P < e * P := mul_lt_mul_of_pos_right h4 hP
  rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_insert_of_notMem,
    Set.encard_insert_of_notMem, Set.encard_singleton]
  · rfl
  · simp only [Set.mem_singleton_iff]; exact ne_of_lt l4
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun h => by rcases h with h | h <;> linarith
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun h => by rcases h with h | h | h <;> linarith
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact fun h => by rcases h with h | h | h | h <;> linarith


theorem sq_eq (M : ℝ) (k : ℤ) : Real.sin M ^ 2 = Real.sin (M - k * Real.pi) ^ 2 := by
  have := sin_sq_shift (M - k * Real.pi) k
  rw [sub_add_cancel] at this
  exact this

theorem sin_sq_bounds (x lo hi : ℝ) (h0 : 0 ≤ lo - hi ^ 3 / 6) (hlo0 : 0 < lo) (hlo : lo ≤ x)
    (hhi : x ≤ hi) (h1 : hi ≤ 1) :
    (lo - hi ^ 3 / 6) ^ 2 ≤ Real.sin x ^ 2 ∧
      Real.sin x ^ 2 ≤ (hi - lo ^ 3 / 6 + hi ^ 5 / 100) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le hlo0 hlo
  have hs1 := Real.sin_ge_sub_cube hx0.le
  have hb := Real.sin_bound (x := x) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at hb
  have e3 : lo ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hlo0.le hlo 3
  have e3' : x ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hx0.le hhi 3
  have e5 : |x| ^ 5 ≤ hi ^ 5 := by
    rw [abs_of_pos hx0]; exact pow_le_pow_left₀ hx0.le hhi 5
  have L : lo - hi ^ 3 / 6 ≤ Real.sin x := by linarith
  have U : Real.sin x ≤ hi - lo ^ 3 / 6 + hi ^ 5 / 100 := by linarith
  exact ⟨pow_le_pow_left₀ h0 L 2, pow_le_pow_left₀ (by linarith) U 2⟩

theorem nums (s1 s2 s11 s55 s0 : ℝ)
    (c1l : (0.592924883899 - 0.592924883903 ^ 3 / 6) ^ 2 ≤ s1)
    (c1u : s1 ≤ (0.592924883903 - 0.592924883899 ^ 3 / 6 + 0.592924883903 ^ 5 / 100) ^ 2)
    (c2l : (0.407075116097 - 0.407075116101 ^ 3 / 6) ^ 2 ≤ s2)
    (c2u : s2 ≤ (0.407075116101 - 0.407075116097 ^ 3 / 6 + 0.407075116101 ^ 5 / 100) ^ 2)
    (c11l : (0.017702844668 - 0.017702844672 ^ 3 / 6) ^ 2 ≤ s11)
    (c11u : s11 ≤ (0.017702844672 - 0.017702844668 ^ 3 / 6 + 0.017702844672 ^ 5 / 100) ^ 2)
    (c55l : (0.0000000050715 - 0.0000000050742 ^ 3 / 6) ^ 2 ≤ s55)
    (c55u : s55 ≤ (0.0000000050742 - 0.0000000050715 ^ 3 / 6 + 0.0000000050742 ^ 5 / 100) ^ 2)
    (c0l : (1 - 0.0222 ^ 2 / 2 : ℝ) ^ 2 ≤ s0) (c0u : s0 ≤ 1) :
    (1 / 2 ≤ s1 * 2 ^ 1 ∧ s1 * 2 ^ 1 ≤ 1) ∧ (1 / 2 ≤ s2 * 2 ^ 2 ∧ s2 * 2 ^ 2 ≤ 1) ∧
    (1 / 2 ≤ s11 * 2 ^ 11 ∧ s11 * 2 ^ 11 ≤ 1) ∧ (1 / 2 ≤ s55 * 2 ^ 55 ∧ s55 * 2 ^ 55 ≤ 1) ∧
    (1 / 2 ≤ s0 * 2 ^ 0 ∧ s0 * 2 ^ 0 ≤ 1) ∧
    s1 * 2 ^ 1 < s2 * 2 ^ 2 ∧ s2 * 2 ^ 2 < s11 * 2 ^ 11 ∧ s11 * 2 ^ 11 < s55 * 2 ^ 55 ∧
    s55 * 2 ^ 55 < s0 * 2 ^ 0 := by
  norm_num at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

end OMA.P420694

theorem OMA.solution : type_of% @OMA.S_mo_420694.main := by
  intro h
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  -- j = 1
  have c1 : Real.sin (((823115919 + 1 : ℕ)) : ℝ) ^ 2 =
      Real.sin (-((823115920 : ℝ) - ((262005935 : ℤ) : ℝ) * Real.pi)) ^ 2 := by
    rw [Real.sin_neg, neg_sq, ← OMA.P420694.sq_eq]; norm_num
  obtain ⟨c1l, c1u⟩ := OMA.P420694.sin_sq_bounds
    (-((823115920 : ℝ) - ((262005935 : ℤ) : ℝ) * Real.pi)) 0.592924883899 0.592924883903
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rw [← c1] at c1l c1u
  -- j = 2
  have c2 : Real.sin (((823115919 + 2 : ℕ)) : ℝ) ^ 2 =
      Real.sin ((823115921 : ℝ) - ((262005935 : ℤ) : ℝ) * Real.pi) ^ 2 := by
    rw [← OMA.P420694.sq_eq]; norm_num
  obtain ⟨c2l, c2u⟩ := OMA.P420694.sin_sq_bounds
    ((823115921 : ℝ) - ((262005935 : ℤ) : ℝ) * Real.pi) 0.407075116097 0.407075116101
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rw [← c2] at c2l c2u
  -- j = 11
  have c11 : Real.sin (((823115919 + 11 : ℕ)) : ℝ) ^ 2 =
      Real.sin (-((823115930 : ℝ) - ((262005938 : ℤ) : ℝ) * Real.pi)) ^ 2 := by
    rw [Real.sin_neg, neg_sq, ← OMA.P420694.sq_eq]; norm_num
  obtain ⟨c11l, c11u⟩ := OMA.P420694.sin_sq_bounds
    (-((823115930 : ℝ) - ((262005938 : ℤ) : ℝ) * Real.pi)) 0.017702844668 0.017702844672
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rw [← c11] at c11l c11u
  -- j = 55
  have c55 : Real.sin (((823115919 + 55 : ℕ)) : ℝ) ^ 2 =
      Real.sin ((823115974 : ℝ) - ((262005952 : ℤ) : ℝ) * Real.pi) ^ 2 := by
    rw [← OMA.P420694.sq_eq]; norm_num
  obtain ⟨c55l, c55u⟩ := OMA.P420694.sin_sq_bounds
    ((823115974 : ℝ) - ((262005952 : ℤ) : ℝ) * Real.pi) 0.0000000050715 0.0000000050742
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rw [← c55] at c55l c55u
  -- j = 0
  have c0 : Real.sin (((823115919 + 0 : ℕ)) : ℝ) ^ 2 =
      Real.cos ((823115919 : ℝ) - ((262005934 : ℤ) : ℝ) * Real.pi - Real.pi / 2) ^ 2 := by
    rw [OMA.P420694.sq_eq _ 262005934, ← Real.sin_add_pi_div_two]; norm_num
  have hs0 : |(823115919 : ℝ) - ((262005934 : ℤ) : ℝ) * Real.pi - Real.pi / 2| ≤ 0.0222 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  have c0l' := Real.one_sub_sq_div_two_le_cos
    (x := (823115919 : ℝ) - ((262005934 : ℤ) : ℝ) * Real.pi - Real.pi / 2)
  have hsq : ((823115919 : ℝ) - ((262005934 : ℤ) : ℝ) * Real.pi - Real.pi / 2) ^ 2 ≤ 0.0222 ^ 2 :=
    by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs0 2
  have c0l : (1 - 0.0222 ^ 2 / 2 : ℝ) ^ 2 ≤ Real.sin (((823115919 + 0 : ℕ)) : ℝ) ^ 2 := by
    rw [c0]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have c0u : Real.sin (((823115919 + 0 : ℕ)) : ℝ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a11, b11⟩, ⟨a55, b55⟩, ⟨a0, b0⟩, o1, o2, o3, o4⟩ :=
    OMA.P420694.nums _ _ _ _ _ c1l c1u c2l c2u c11l c11u c55l c55u c0l c0u
  have m1 := OMA.P420694.mem_of 823115919 1 a1 b1
  have m2 := OMA.P420694.mem_of 823115919 2 a2 b2
  have m11 := OMA.P420694.mem_of 823115919 11 a11 b11
  have m55 := OMA.P420694.mem_of 823115919 55 a55 b55
  have m0 := OMA.P420694.mem_of 823115919 0 a0 b0
  have := OMA.P420694.five_le _ _ _ _ _ _ (by positivity) _ m1 m2 m11 m55 m0 o1 o2 o3 o4
  exact absurd (h (-((823115919 : ℕ) : ℤ))) (not_lt.2 this)
