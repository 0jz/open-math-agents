import OMAReductions.R_Green36_green_36_R1_H2_R1

open Filter
open scoped Pointwise Classical

namespace OMA.G36H1

theorem root_le (x y : ℝ) (hx : 0 ≤ x) (d : ℕ) (hd : 1 ≤ d) (h : x ^ d ≤ y) :
    x ≤ y ^ ((1 : ℝ) / d) := by
  have hd0 : d ≠ 0 := by omega
  calc x = (x ^ d) ^ ((1 : ℝ) / d) := by
        rw [one_div, Real.pow_rpow_inv_natCast hx hd0]
    _ ≤ y ^ ((1 : ℝ) / d) := Real.rpow_le_rpow (by positivity) h (by positivity)

theorem le_root (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (d : ℕ) (hd : 1 ≤ d) (h : y ≤ x ^ d) :
    y ^ ((1 : ℝ) / d) ≤ x := by
  have hd0 : d ≠ 0 := by omega
  calc y ^ ((1 : ℝ) / d) ≤ (x ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hy h (by positivity)
    _ = x := by rw [one_div, Real.pow_rpow_inv_natCast hx hd0]

theorem pow_root (n : ℝ) (hn : 0 ≤ n) (m d : ℕ) (hd : 1 ≤ d) :
    ((n ^ m : ℝ)) ^ ((1 : ℝ) / d) = n ^ ((m : ℝ) / d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
  congr 1; ring

end OMA.G36H1

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro h d N hd
  obtain ⟨n, hN, hn, H, i1, i2, A, B, hcard, hAB, hprop⟩ := h d N hd
  refine ⟨n, hN, hn, H, i1, i2, A, B, ?_, ?_, hprop⟩
  · have h1 : ((Nat.card H : ℝ)) ^ d ≤ ((n : ℝ) ^ (2 * d + 1)) := by exact_mod_cast hcard
    have h2 := OMA.G36H1.root_le _ _ (Nat.cast_nonneg _) d hd h1
    rw [OMA.G36H1.pow_root _ (Nat.cast_nonneg _) _ d hd] at h2
    convert h2 using 2
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    push_cast; field_simp
  · intro i
    have h1 : ((n : ℝ) ^ (2 * d - 1)) ≤ (((A i).card : ℝ) * ((B i).card : ℝ)) ^ d := by
      exact_mod_cast hAB i
    have h2 := OMA.G36H1.le_root _ _ (by positivity) (by positivity) d hd h1
    rw [OMA.G36H1.pow_root _ (Nat.cast_nonneg _) _ d hd] at h2
    convert h2 using 2
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [Nat.cast_sub (by omega)]
    push_cast; field_simp
