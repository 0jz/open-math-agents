import OMAStatements.S_mo_287569
import Mathlib

namespace OMA.W216

open Filter Set MeasureTheory Asymptotics Topology

noncomputable def f (x : ℝ) : ℝ :=
  Real.exp (-1 * x) - 3 * Real.exp (-2 * x) + 2 * Real.exp (-4 * x)

noncomputable def g (x : ℝ) : ℝ :=
  Real.exp (-x) * (1 - Real.exp (-x)) / ((1 + Real.exp (-x)) * (1 + Real.exp (-x) ^ 2))

theorem f_eq (x : ℝ) : f x = Real.exp (-x) - 3 * Real.exp (-x) ^ 2 + 2 * Real.exp (-x) ^ 4 := by
  unfold f
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 3 <;> ring_nf

theorem hf1 (m : ℕ) : f =O[atTop] (fun x : ℝ => x ^ (-(m : ℝ))) := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop (a := 1) one_pos (-(m : ℝ))).isBigO
  have h2 := (isLittleO_exp_neg_mul_rpow_atTop (a := 2) two_pos (-(m : ℝ))).isBigO
  have h4 := (isLittleO_exp_neg_mul_rpow_atTop (a := 4) four_pos (-(m : ℝ))).isBigO
  exact (h1.sub (h2.const_mul_left 3)).add (h4.const_mul_left 2)

theorem hf2 : f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (1 : ℝ)) := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [f_eq, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0]
  have ht0 : 0 < Real.exp (-x) := Real.exp_pos _
  have ht1 : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith)
    simpa using this
  have h1 : 1 - Real.exp (-x) ≤ x := by
    have := Real.add_one_le_exp (-x); linarith
  set t := Real.exp (-x)
  rw [abs_le]
  constructor <;> nlinarith [mul_pos ht0 (sub_pos.2 ht1), mul_pos ht0 ht0, mul_pos (mul_pos ht0 ht0) (sub_pos.2 ht1), mul_pos (mul_pos ht0 ht0) ht0]

theorem hf3 : IntegrableOn f (Ioi 0) := by
  have h1 := exp_neg_integrableOn_Ioi 0 (b := 1) one_pos
  have h2 := exp_neg_integrableOn_Ioi 0 (b := 2) two_pos
  have h4 := exp_neg_integrableOn_Ioi 0 (b := 4) four_pos
  exact (h1.sub (h2.const_mul 3)).add (h4.const_mul 2)

theorem hf4 : (∫ x in Ioi 0, f x) = 0 := by
  have h1 := exp_neg_integrableOn_Ioi 0 (b := 1) one_pos
  have h2 := exp_neg_integrableOn_Ioi 0 (b := 2) two_pos
  have h4 := exp_neg_integrableOn_Ioi 0 (b := 4) four_pos
  have i2 : Integrable (fun x : ℝ => 3 * Real.exp (-2 * x)) (volume.restrict (Ioi 0)) := h2.const_mul 3
  have i4 : Integrable (fun x : ℝ => 2 * Real.exp (-4 * x)) (volume.restrict (Ioi 0)) := h4.const_mul 2
  have i12 : Integrable (fun x : ℝ => Real.exp (-1 * x) - 3 * Real.exp (-2 * x))
      (volume.restrict (Ioi 0)) := h1.sub i2
  unfold f
  rw [integral_add i12 i4, integral_sub h1 i2, integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (by norm_num) 0, integral_exp_mul_Ioi (by norm_num) 0,
    integral_exp_mul_Ioi (by norm_num) 0]
  norm_num

theorem tsum_f (x : ℝ) (hx : 0 < x) : (∑' n : ℕ, f (((n : ℝ) + 1) * x)) = g x := by
  have ht0 : 0 < Real.exp (-x) := Real.exp_pos _
  have ht1 : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith)
    simpa using this
  have key : ∀ n : ℕ, f (((n : ℝ) + 1) * x) =
      Real.exp (-x) * Real.exp (-x) ^ n - 3 * (Real.exp (-x) ^ 2 * (Real.exp (-x) ^ 2) ^ n)
        + 2 * (Real.exp (-x) ^ 4 * (Real.exp (-x) ^ 4) ^ n) := by
    intro n
    rw [f_eq]
    have : Real.exp (-(((n : ℝ) + 1) * x)) = Real.exp (-x) * Real.exp (-x) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [this]; ring
  set t := Real.exp (-x)
  have s1 := (hasSum_geometric_of_lt_one ht0.le ht1).mul_left t
  have s2 := (hasSum_geometric_of_lt_one (r := t ^ 2) (by positivity) (by nlinarith)).mul_left (t ^ 2)
  have s4 := (hasSum_geometric_of_lt_one (r := t ^ 4) (by positivity)
    (by nlinarith [pow_pos ht0 2, pow_pos ht0 3, mul_pos ht0 (sub_pos.2 ht1)])).mul_left (t ^ 4)
  have hs := (s1.sub (s2.mul_left 3)).add (s4.mul_left 2)
  simp_rw [key]
  rw [hs.tsum_eq]
  unfold g
  have e1 : 1 - t ≠ 0 := by linarith
  have e2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have e4 : 1 - t ^ 4 ≠ 0 := by
    have : (1 - t ^ 4) = (1 - t) * (1 + t) * (1 + t ^ 2) := by ring
    rw [this]; positivity
  have e5 : (1 + t) ≠ 0 := by positivity
  have e6 : (1 + t ^ 2) ≠ 0 := by positivity
  show t * (1 - t)⁻¹ - 3 * (t ^ 2 * (1 - t ^ 2)⁻¹) + 2 * (t ^ 4 * (1 - t ^ 4)⁻¹)
    = t * (1 - t) / ((1 + t) * (1 + t ^ 2))
  have h2 : (1 - t ^ 2) = (1 - t) * (1 + t) := by ring
  have h4 : (1 - t ^ 4) = (1 - t) * (1 + t) * (1 + t ^ 2) := by ring
  rw [h4, h2]
  field_simp
  ring

theorem g_pos (x : ℝ) (hx : 0 < x) : 0 < g x := by
  have ht0 : 0 < Real.exp (-x) := Real.exp_pos _
  have ht1 : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith)
    simpa using this
  unfold g
  have : 0 < 1 - Real.exp (-x) := by linarith
  positivity

theorem g_le (x : ℝ) (hx : 0 < x) : g x ≤ Real.exp (-x) := by
  have ht0 : 0 < Real.exp (-x) := Real.exp_pos _
  have ht1 : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith)
    simpa using this
  unfold g
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos ht0 ht0, mul_pos (mul_pos ht0 ht0) ht0]

theorem g_cont : Continuous g := by
  unfold g
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro x
  have ht0 : 0 < Real.exp (-x) := Real.exp_pos _
  positivity

theorem g_int : IntegrableOn g (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 (b := 1) one_pos
  refine Integrable.mono' h1 g_cont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun x hx => ?_
  rw [Real.norm_eq_abs, abs_of_pos (g_pos x hx)]
  exact g_le x hx

theorem g_integral_pos : 0 < ∫ x in Ioi (0 : ℝ), g x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ g_int]
  · have : Function.support g ∩ Ioi 0 = Ioi 0 := by
      ext x
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro hx
      exact (g_pos x hx).ne'
    rw [this]
    simp
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun x hx => (g_pos x hx).le

end OMA.W216

open Filter Set MeasureTheory Asymptotics Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287569.main) := by
  intro h
  obtain ⟨h1, h2⟩ := h OMA.W216.f OMA.W216.hf1 ⟨1, one_pos, OMA.W216.hf2⟩ OMA.W216.hf3 OMA.W216.hf4
  rw [h2] at h1
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => OMA.W216.tsum_f x hx)] at h1
  exact absurd h1 OMA.W216.g_integral_pos.ne'
