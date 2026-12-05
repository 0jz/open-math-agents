import OMAStatements.S_mo_440419
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.Aux440419

lemma exp_le_poly (t : ℝ) (ht : 0 < t) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (t - t * r) ≤
      (Real.exp (2 * t) * (n.factorial : ℝ) / t ^ n) * (1 + r) ^ (-(n : ℝ)) := by
  have h1 : (t * (1 + r)) ^ n / (n.factorial : ℝ) ≤ Real.exp (t * (1 + r)) :=
    Real.pow_div_factorial_le_exp (t * (1 + r)) (by positivity) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hpos : 0 < (t * (1 + r)) ^ n / (n.factorial : ℝ) := by positivity
  have h2 : Real.exp (t - t * r) = Real.exp (2 * t) * (Real.exp (t * (1 + r)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have h3 : (Real.exp (t * (1 + r)))⁻¹ ≤ ((t * (1 + r)) ^ n / (n.factorial : ℝ))⁻¹ :=
    inv_anti₀ hpos h1
  rw [h2, Real.rpow_neg (by positivity), Real.rpow_natCast]
  calc Real.exp (2 * t) * (Real.exp (t * (1 + r)))⁻¹
      ≤ Real.exp (2 * t) * ((t * (1 + r)) ^ n / (n.factorial : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = (Real.exp (2 * t) * (n.factorial : ℝ) / t ^ n) * ((1 + r) ^ n)⁻¹ := by
        rw [mul_pow]
        field_simp

lemma rpow_ge (s : ℝ) (hs : 1 / 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) : r - 1 ≤ r ^ (2 * s) := by
  rcases le_total r 1 with h | h
  · have : 0 ≤ r ^ (2 * s) := Real.rpow_nonneg hr _
    linarith
  · have : r ≤ r ^ (2 * s) := Real.self_le_rpow_of_one_le h (by linarith)
    linarith

noncomputable def B (d : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.exp (2 * t) * ((d + 1).factorial : ℝ) / t ^ (d + 1)) * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ))

lemma B_integrable (d : ℕ) (t : ℝ) : Integrable (B d t) := by
  have h : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  exact (integrable_one_add_norm h).const_mul _

lemma g_le_B (d : ℕ) (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 1 / 2 ≤ s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-t * ‖ξ‖ ^ (2 * s)) ≤ B d t ξ := by
  have h1 := rpow_ge s hs ‖ξ‖ (norm_nonneg _)
  have h2 : Real.exp (-t * ‖ξ‖ ^ (2 * s)) ≤ Real.exp (t - t * ‖ξ‖) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact h2.trans (exp_le_poly t ht (d + 1) ‖ξ‖ (norm_nonneg _))

lemma integrand_integrable (d : ℕ) (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 1 / 2 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * s)) : ℝ) : ℂ)) := by
  refine (B_integrable d t).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact g_le_B d t ht s hs ξ

lemma tendsto_diff (d : ℕ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun s : ℝ => ∫ ξ : EuclideanSpace ℝ (Fin d),
      |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))|) (𝓝 1) (𝓝 0) := by
  have key : Tendsto (fun s : ℝ => ∫ ξ : EuclideanSpace ℝ (Fin d),
      |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))|) (𝓝 1)
      (𝓝 (∫ _ξ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (B d t) ?_ ?_ (B_integrable d t) ?_
    · refine Filter.Eventually.of_forall fun s => ?_
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [eventually_ge_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
      refine Filter.Eventually.of_forall fun ξ => ?_
      have h1 := g_le_B d t ht s hs ξ
      have h2 := g_le_B d t ht 1 (by norm_num) ξ
      have h3 := Real.exp_pos (-t * ‖ξ‖ ^ (2 * s))
      have h4 := Real.exp_pos (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith
    · refine Filter.Eventually.of_forall fun ξ => ?_
      have h1 : Tendsto (fun s : ℝ => 2 * s) (𝓝 1) (𝓝 (2 * 1)) :=
        (continuous_const.mul continuous_id).tendsto 1
      have h2 : Tendsto (fun s : ℝ => ‖ξ‖ ^ (2 * s)) (𝓝 1) (𝓝 (‖ξ‖ ^ (2 * (1 : ℝ)))) :=
        (Real.continuousAt_const_rpow' (by norm_num)).tendsto.comp h1
      have h3 : Tendsto (fun s : ℝ => Real.exp (-t * ‖ξ‖ ^ (2 * s))) (𝓝 1)
          (𝓝 (Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))))) :=
        (Real.continuous_exp.tendsto _).comp (h2.const_mul (-t))
      have h4 := (h3.sub_const (Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))))).abs
      simpa using h4
  simpa using key

lemma real_const_identity (d : ℕ) (t : ℝ) (ht : 0 < t) :
    ((2 * Real.pi)⁻¹) ^ d * (Real.pi / t) ^ ((d : ℝ) / 2)
      = (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  have hpi := Real.pi_pos
  have h1 : (2 * Real.pi) ^ d
      = (4 * Real.pi * t) ^ ((d : ℝ) / 2) * (Real.pi / t) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h0 : 4 * Real.pi * t * (Real.pi / t) = (2 * Real.pi) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      field_simp
      ring
    rw [h0, ← Real.rpow_mul (by positivity)]
    rw [show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
  have h2 : 0 < (Real.pi / t) ^ ((d : ℝ) / 2) := by positivity
  have h3 : 0 < (4 * Real.pi * t) ^ ((d : ℝ) / 2) := by positivity
  rw [inv_pow, h1, neg_div, Real.rpow_neg (by positivity)]
  field_simp

lemma gaussian_eq (d : ℕ) (t : ℝ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d *
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
          ((Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ)
      = ((OMA.S_mo_440419.heat d t x : ℝ) : ℂ) := by
  have h1 : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
          ((Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ)
        = Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
    intro ξ
    rw [mul_one, Real.rpow_two, Complex.exp_add, mul_comm]
    congr 1
    push_cast
    rfl
  simp_rw [h1]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using ht) Complex.I x]
  rw [finrank_euclideanSpace_fin]
  unfold OMA.S_mo_440419.heat
  rw [← real_const_identity d t ht]
  have h2 : ((Real.pi : ℂ) / (t : ℂ)) ^ ((d : ℂ) / 2)
      = (((Real.pi / t) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [h2]
  have h3 : Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (t : ℂ)))
      = ((Real.exp (-‖x‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Complex.I_sq]
    ring
  rw [h3]
  push_cast
  ring

end OMA.Aux440419

theorem OMA.solution : type_of% @OMA.S_mo_440419.main := by
  intro d t ht ε hε
  have hc : (0 : ℝ) < ((2 * Real.pi)⁻¹) ^ d := by positivity
  have hev : ∀ᶠ s in 𝓝 (1 : ℝ), (∫ ξ : EuclideanSpace ℝ (Fin d),
      |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))|)
        < ε / ((2 * Real.pi)⁻¹) ^ d :=
    (OMA.Aux440419.tendsto_diff d t ht).eventually (eventually_lt_nhds (by positivity))
  have hev2 : ∀ᶠ s in 𝓝 (1 : ℝ), (1 / 2 : ℝ) ≤ s := eventually_ge_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hev2] with s hs1 hs2
  intro x
  rw [← OMA.Aux440419.gaussian_eq d t ht x]
  unfold OMA.S_mo_440419.P
  rw [← mul_sub, ← integral_sub (OMA.Aux440419.integrand_integrable d t ht s hs2 x)
    (OMA.Aux440419.integrand_integrable d t ht 1 (by norm_num) x), norm_mul]
  have hn : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d‖ = ((2 * Real.pi)⁻¹) ^ d := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  have hle : ‖∫ ξ : EuclideanSpace ℝ (Fin d),
      (Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * s)) : ℝ) : ℂ) -
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ))‖
      ≤ ∫ ξ : EuclideanSpace ℝ (Fin d),
        |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))| := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    show ‖_‖ = _
    rw [← mul_sub, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ ((2 * Real.pi)⁻¹) ^ d * ∫ ξ : EuclideanSpace ℝ (Fin d),
        |Real.exp (-t * ‖ξ‖ ^ (2 * s)) - Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ)))| :=
        mul_le_mul_of_nonneg_left hle hc.le
    _ < ((2 * Real.pi)⁻¹) ^ d * (ε / ((2 * Real.pi)⁻¹) ^ d) := mul_lt_mul_of_pos_left hs1 hc
    _ = ε := by field_simp
