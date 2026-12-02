import OMAStatements.S_mo_507483
import Mathlib

namespace OMA.W250B

lemma rt (x : ℝ) (hx : 0 ≤ x) (j m : ℕ) (hj : 0 < j) (hm : j * m = 12) :
    x ^ ((1 : ℝ) / (j : ℝ)) = (x ^ ((1 : ℝ) / 12)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have : (j : ℝ) * (m : ℝ) = 12 := by exact_mod_cast hm
  field_simp
  linarith

lemma hh (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 20 * (t^8+t^7+t^6+t^5+t^4+t^3+t^2+t+1) - 90 * (t^2+t+1) + 140 := by
  have hu : 0 ≤ 1 - t := by linarith
  nlinarith [mul_nonneg ht0 hu, sq_nonneg (t - 3/4),
    mul_nonneg (pow_nonneg ht0 3) (sq_nonneg (t - 3/4)),
    mul_nonneg (pow_nonneg ht0 4) (sq_nonneg (t - 3/4)),
    mul_nonneg (pow_nonneg ht0 5) (sq_nonneg (t - 3/4)),
    mul_nonneg (pow_nonneg ht0 6) (sq_nonneg (t - 3/4)),
    mul_nonneg ht0 (sq_nonneg (t - 3/4)), mul_nonneg (pow_nonneg ht0 2) (sq_nonneg (t - 3/4))]

lemma hlow (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 2 + 20 * t ^ 12 - 90 * t ^ 6 + 140 * t ^ 4 - 70 * t ^ 3 := by
  have hu : 0 ≤ 1 - t := by linarith
  nlinarith [mul_nonneg ht0 hu, sq_nonneg (t - 9/10),
    mul_nonneg (pow_nonneg ht0 3) (sq_nonneg (t - 9/10)),
    mul_nonneg (pow_nonneg ht0 4) (sq_nonneg (t - 9/10)),
    mul_nonneg (pow_nonneg ht0 5) (sq_nonneg (t - 9/10)),
    mul_nonneg (pow_nonneg ht0 6) (sq_nonneg (t - 9/10)),
    mul_nonneg ht0 (sq_nonneg (t - 9/10)), mul_nonneg (pow_nonneg ht0 2) (sq_nonneg (t - 9/10)),
    mul_nonneg (pow_nonneg ht0 3) hu, mul_nonneg (pow_nonneg ht0 6) hu,
    mul_nonneg (pow_nonneg ht0 10) (sq_nonneg (t - 9/10))]

end OMA.W250B

theorem OMA.solution : type_of% @OMA.S_mo_507483.main := by
  intro n hn x hx0 hx1
  have h1 := OMA.W250B.rt x hx0 1 12 (by norm_num) (by norm_num)
  have h2 := OMA.W250B.rt x hx0 2 6 (by norm_num) (by norm_num)
  have h3 := OMA.W250B.rt x hx0 3 4 (by norm_num) (by norm_num)
  have h4 := OMA.W250B.rt x hx0 4 3 (by norm_num) (by norm_num)
  set t := x ^ ((1 : ℝ) / 12) with htdef
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one hx0 hx1 (by norm_num)
  have hu : 0 ≤ 1 - t := by linarith
  norm_num at h1 h2 h3 h4
  have h12 : 0 ≤ t ^ 12 := pow_nonneg ht0 12
  have h12' : t ^ 12 ≤ 1 := pow_le_one₀ ht0 ht1
  rw [abs_le]
  interval_cases n
  · simp [OMA.S_mo_507483.f]
  · rw [OMA.S_mo_507483.f, Finset.Icc_self, Finset.sum_singleton]
    simp only [OMA.S_mo_507483.k]
    norm_num [Nat.choose]
    rw [h1]
    constructor <;> nlinarith
  · rw [OMA.S_mo_507483.f, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self,
      Finset.sum_singleton]
    simp only [OMA.S_mo_507483.k]
    norm_num [Nat.choose]
    rw [h2, h1]
    set s := t ^ 6
    have hs0 : 0 ≤ s := pow_nonneg ht0 6
    have hs1 : s ≤ 1 := pow_le_one₀ ht0 ht1
    have e : t ^ 12 = s ^ 2 := by rw [← pow_mul]
    rw [e]
    constructor <;> nlinarith [sq_nonneg (2 * s - 1)]
  · rw [OMA.S_mo_507483.f, Finset.sum_Icc_succ_top (by norm_num),
      Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton]
    simp only [OMA.S_mo_507483.k]
    norm_num [Nat.choose]
    rw [h2, h3, h1]
    set s := t ^ 2
    have hs0 : 0 ≤ s := pow_nonneg ht0 2
    have hs1 : s ≤ 1 := pow_le_one₀ ht0 ht1
    have hv : 0 ≤ 1 - s := by linarith
    have e1 : t ^ 12 = s ^ 6 := by rw [← pow_mul]
    have e2 : t ^ 6 = s ^ 3 := by rw [← pow_mul]
    have e3 : t ^ 4 = s ^ 2 := by rw [← pow_mul]
    rw [e1, e2, e3]
    constructor
    · nlinarith [mul_nonneg hs0 hv, mul_nonneg (mul_nonneg hs0 hs0) hv,
        mul_nonneg (pow_nonneg hs0 3) hv, mul_nonneg (pow_nonneg hs0 4) hv,
        mul_nonneg (pow_nonneg hs0 5) hv]
    · nlinarith [mul_nonneg hs0 hv, mul_nonneg (mul_nonneg hs0 hs0) hv,
        mul_nonneg (pow_nonneg hs0 3) hv, mul_nonneg (pow_nonneg hs0 4) hv,
        mul_nonneg (pow_nonneg hs0 5) hv, sq_nonneg (s - 1), sq_nonneg (s ^ 2 - 1)]
  · rw [OMA.S_mo_507483.f, Finset.sum_Icc_succ_top (by norm_num),
      Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [OMA.S_mo_507483.k]
    norm_num [Nat.choose]
    rw [h2, h3, h4, h1]
    have hh := OMA.W250B.hh t ht0 ht1
    have hlow := OMA.W250B.hlow t ht0 ht1
    have hg : 20 * t ^ 9 - 90 * t ^ 3 + 140 * t - 70
        = -(1 - t) * (20 * (t^8+t^7+t^6+t^5+t^4+t^3+t^2+t+1) - 90 * (t^2+t+1) + 140) := by ring
    have hg2 : 20 * t ^ 9 - 90 * t ^ 3 + 140 * t - 70 ≤ 0 := by
      rw [hg]; nlinarith [mul_nonneg hu hh]
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    have hup := mul_nonpos_iff.2 (Or.inl ⟨ht3, hg2⟩)
    have e : t ^ 3 * (20 * t ^ 9 - 90 * t ^ 3 + 140 * t - 70)
        = 20 * t ^ 12 - 90 * t ^ 6 + 140 * t ^ 4 - 70 * t ^ 3 := by ring
    clear_value t
    clear h1 h2 h3 h4 htdef hh hg
    constructor
    · linarith
    · linarith
