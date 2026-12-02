import OMAStatements.S_mo_463169
import Mathlib

namespace OMA.W290E

open Real

noncomputable def B (x : ℝ) : ℝ := 1 + (1/5 : ℝ) ^ 2 + 2 * (1/5) * cos x

noncomputable def YA : ℝ := (139/100 : ℝ) ^ (10000 : ℕ)

noncomputable def YC : ℝ := (1372/1000 : ℝ) ^ (10000 : ℕ)

lemma YC_nonneg : 0 ≤ YC := by unfold YC; positivity

noncomputable def G (x : ℝ) : ℝ := B x ^ (10000 : ℕ) * (|20002 * cos x - 4000| - 20002 * |sin x|)

lemma G_cont : Continuous G := by
  unfold G B; fun_prop

lemma B_nonneg (x : ℝ) : 0 ≤ B x := by
  unfold B; nlinarith [neg_one_le_cos x]

lemma hA (x : ℝ) (hx : |x| ≤ 1/2) : 3500 * YA ≤ G x := by
  have hx2 : x ^ 2 ≤ 1/4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hc : 7/8 ≤ cos x := by nlinarith [one_sub_sq_div_two_le_cos (x := x)]
  have hs : |sin x| ≤ 1/2 := (abs_sin_le_abs).trans hx
  have hB : (139/100 : ℝ) ≤ B x := by unfold B; nlinarith
  have hW : YA ≤ B x ^ (10000 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hB _
  have hF : 3500 ≤ |20002 * cos x - 4000| - 20002 * |sin x| := by
    have := le_abs_self (20002 * cos x - 4000)
    linarith
  unfold G
  have h0 : (0:ℝ) ≤ YA := by unfold YA; positivity
  calc 3500 * YA = YA * 3500 := by ring
    _ ≤ B x ^ (10000 : ℕ) * (|20002 * cos x - 4000| - 20002 * |sin x|) :=
      mul_le_mul hW hF (by norm_num) (pow_nonneg (B_nonneg x) _)

lemma hB0 (x : ℝ) (hx : |x| ≤ 3/5) : 0 ≤ G x := by
  have hx2 : x ^ 2 ≤ 9/25 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hc : 41/50 ≤ cos x := by nlinarith [one_sub_sq_div_two_le_cos (x := x)]
  have hs : |sin x| ≤ 3/5 := (abs_sin_le_abs).trans hx
  have hF : 0 ≤ |20002 * cos x - 4000| - 20002 * |sin x| := by
    have := le_abs_self (20002 * cos x - 4000)
    linarith
  unfold G
  exact mul_nonneg (pow_nonneg (B_nonneg x) _) hF

lemma cos35 : cos (3/5 : ℝ) ≤ 83/100 := by
  have h := Real.cos_bound (x := 3/5) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_le] at h
  rw [abs_of_pos (by norm_num : (0:ℝ) < 3/5)] at h
  norm_num at h
  linarith [h.2]

lemma hC (x : ℝ) (hx : 3/5 ≤ |x|) (hx' : |x| ≤ π) :
    -(20002 * YC) ≤ G x := by
  have hc : cos x ≤ 83/100 := by
    rw [← Real.cos_abs]
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hx' hx).trans cos35
  have hB : B x ≤ 1372/1000 := by unfold B; nlinarith
  have hW : B x ^ (10000 : ℕ) ≤ YC :=
    pow_le_pow_left₀ (B_nonneg x) hB _
  have hF : -20002 ≤ |20002 * cos x - 4000| - 20002 * |sin x| := by
    have := abs_nonneg (20002 * cos x - 4000)
    have := abs_sin_le_one x
    linarith
  unfold G
  have hW0 : 0 ≤ B x ^ (10000 : ℕ) := pow_nonneg (B_nonneg x) _
  calc -(20002 * YC) = YC * (-20002) := by ring
    _ ≤ B x ^ (10000 : ℕ) * (-20002) := mul_le_mul_of_nonpos_right hW (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hF hW0

lemma piece (u v c : ℝ) (huv : u ≤ v) (hb : ∀ x ∈ Set.Icc u v, c ≤ G x) :
    (v - u) * c ≤ ∫ x in u..v, G x := by
  have := intervalIntegral.integral_mono_on huv
    (intervalIntegrable_const : IntervalIntegrable (fun _ => c) MeasureTheory.volume u v)
    (G_cont.intervalIntegrable u v) hb
  simpa using this

lemma ratio : 131 * YC ≤ YA := by
  have h1 : (1372/1000 : ℝ) * (1 + 13/1000) ≤ 139/100 := by norm_num
  have h2 := one_add_mul_le_pow (a := (13/1000 : ℝ)) (by norm_num) 10000
  have h3 : ((1372/1000 : ℝ) * (1 + 13/1000)) ^ (10000 : ℕ) ≤ YA :=
    pow_le_pow_left₀ (by norm_num) h1 _
  rw [mul_pow] at h3
  have h4 : (0:ℝ) ≤ YC := YC_nonneg
  have h5 : (131 : ℝ) ≤ 1 + ((10000 : ℕ) : ℝ) * (13/1000) := by norm_num
  have h6 : (131 : ℝ) ≤ (1 + 13/1000 : ℝ) ^ (10000 : ℕ) := h5.trans h2
  change YC * (1 + 13/1000 : ℝ) ^ (10000 : ℕ) ≤ YA at h3
  calc 131 * YC = YC * 131 := by ring
    _ ≤ YC * (1 + 13/1000 : ℝ) ^ (10000 : ℕ) := mul_le_mul_of_nonneg_left h6 h4
    _ ≤ YA := h3

lemma Gpos : 0 < ∫ x in (-π)..π, G x := by
  have hi : ∀ u v : ℝ, IntervalIntegrable G MeasureTheory.volume u v :=
    fun u v => G_cont.intervalIntegrable u v
  have hpi := Real.pi_gt_three
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-π) (-(3/5))) (hi (-(3/5)) π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(3/5)) (-(1/2))) (hi (-(1/2)) π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(1/2)) (1/2)) (hi (1/2) π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1/2) (3/5)) (hi (3/5) π)]
  have p1 := piece (-π) (-(3/5)) (-(20002 * YC)) (by linarith)
    (fun x hx => hC x (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
      (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1]))
  have p2 := piece (-(3/5)) (-(1/2)) 0 (by norm_num)
    (fun x hx => hB0 x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]))
  have p3 := piece (-(1/2)) (1/2) (3500 * YA) (by norm_num)
    (fun x hx => hA x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]))
  have p4 := piece (1/2) (3/5) 0 (by norm_num)
    (fun x hx => hB0 x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]))
  have p5 := piece (3/5) π (-(20002 * YC)) (by linarith)
    (fun x hx => hC x (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
      (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]))
  have hr := ratio
  have hpi2 := Real.pi_lt_d2
  have hX := YC_nonneg
  have hYA : 0 < YA := by unfold YA; positivity
  nlinarith [mul_le_mul_of_nonneg_right hpi2.le hX]

end OMA.W290E

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_463169.main := by
  intro h
  have key := h 20000 (1/5) (by norm_num) ⟨by norm_num, by norm_num⟩ 0
  have hn : (20000 : ℝ) / 2 = ((10000 : ℕ) : ℝ) := by norm_num
  have hcont : ∀ p : ℝ, Continuous (fun x : ℝ => (1 + (1/5 : ℝ) ^ 2 + 2 * (1/5) * cos x) ^ (10000 : ℕ) *
      |(2 + 20000) * cos (x + p) - 20000 * (1/5) * cos p|) := fun p => by fun_prop
  have e : OMA.S_mo_463169.f 20000 (1/5) 0 - OMA.S_mo_463169.f 20000 (1/5) (π/2) =
      ∫ x in (-π)..π, OMA.W290E.G x := by
    unfold OMA.S_mo_463169.f
    simp only [hn, Real.rpow_natCast]
    rw [← intervalIntegral.integral_sub ((hcont 0).intervalIntegrable _ _)
      ((hcont (π/2)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [OMA.W290E.G, OMA.W290E.B, add_zero, cos_zero, cos_add_pi_div_two, cos_pi_div_two]
    have : |(2 + 20000 : ℝ) * -sin x - 20000 * (1/5) * 0| = 20002 * |sin x| := by
      rw [show (2 + 20000 : ℝ) * -sin x - 20000 * (1/5) * 0 = -(20002 * sin x) by ring, abs_neg,
        abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 20002)]
    rw [this, show (2 + 20000 : ℝ) * cos x - 20000 * (1/5) * 1 = 20002 * cos x - 4000 by ring]
    generalize (1 + (1/5 : ℝ) ^ 2 + 2 * (1/5) * cos x) ^ (10000 : ℕ) = W
    ring
  have := OMA.W290E.Gpos
  linarith
