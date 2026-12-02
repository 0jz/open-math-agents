import OMAStatements.S_mo_349191
import Mathlib

namespace OMA.W278D

open MeasureTheory Set

lemma pointwise (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |x| * (Real.exp (-(x ^ 2 / 2)) * (x ^ 2 / 2) ^ (((n : ℝ) + 1 / 2) - 1)) =
      (Real.sqrt 2 / 2 ^ n) * (Real.exp (-(x ^ 2) / 2) * x ^ (2 * n)) := by
  have hb : 0 < x ^ 2 / 2 := by positivity
  have e1 : ((n : ℝ) + 1 / 2) - 1 = (n : ℝ) - 1 / 2 := by ring
  rw [e1, Real.rpow_sub hb, Real.rpow_natCast, ← Real.sqrt_eq_rpow, abs_of_pos hx]
  have hs : Real.sqrt (x ^ 2 / 2) = x / Real.sqrt 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hx.le]
  rw [hs, neg_div, div_pow, ← pow_mul]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  field_simp

end OMA.W278D

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_349191.main := by
  intro η hη n
  set s : ℝ := (n : ℝ) + 1 / 2 with hs_def
  have hs : 0 < s := by positivity
  set z : ℝ := η ^ 2 / 2 with hz_def
  have hz : 0 ≤ z := by positivity
  set F : ℝ → ℝ := fun t => Real.exp (-t) * t ^ (s - 1) with hF
  have hint := Real.GammaIntegral_convergent hs
  have hsplit : Real.Gamma s - OMA.S_mo_349191.upperGamma s z = ∫ t in Ioc 0 z, F t := by
    rw [Real.Gamma_eq_integral hs, OMA.S_mo_349191.upperGamma, ← Ioc_union_Ioi_eq_Ioi hz,
      setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi]
    · ring
    · exact hint.mono_set (Ioc_subset_Ioi_self)
    · exact hint.mono_set (Ioi_subset_Ioi hz)
  have himg : (fun x : ℝ => x ^ 2 / 2) '' Ioc 0 η = Ioc 0 z := by
    ext t
    constructor
    · rintro ⟨x, ⟨hx0, hxη⟩, rfl⟩
      refine ⟨by positivity, ?_⟩
      simp only [hz_def]
      have : x ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hx0.le hxη 2
      linarith
    · rintro ⟨ht0, htz⟩
      refine ⟨Real.sqrt (2 * t), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_le_left hη.le]
        simp only [hz_def] at htz
        linarith
      · simp only
        rw [Real.sq_sqrt (by linarith)]
        ring
  have hcov : ∫ t in Ioc 0 z, F t = ∫ x in Ioc 0 η, |x| • F (x ^ 2 / 2) := by
    rw [← himg]
    apply integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    · intro x _
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
      exact h1.hasDerivWithinAt
    · intro a ha b hb hab
      simp only at hab
      have h1 : a ^ 2 = b ^ 2 := by linarith
      exact (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).mp h1
  have hpt : ∫ x in Ioc 0 η, |x| • F (x ^ 2 / 2) =
      ∫ x in Ioc 0 η, (Real.sqrt 2 / 2 ^ n) * (Real.exp (-(x ^ 2) / 2) * x ^ (2 * n)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [smul_eq_mul, hF]
    exact OMA.W278D.pointwise n x hx.1
  rw [integral_const_mul] at hpt
  set h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / 2) * x ^ (2 * n) with hh
  have hcont : Continuous h := by fun_prop
  have hsym : ∫ x in -η..η, h x = 2 * ∫ x in Ioc 0 η, h x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg : ∫ x in -η..0, h x = ∫ x in (0:ℝ)..η, h x := by
      have : ∫ x in -η..0, h x = ∫ x in -η..0, h (-x) := by
        congr 1; funext x; simp only [hh]; rw [neg_sq, Even.neg_pow ⟨n, by ring⟩]
      rw [this, intervalIntegral.integral_comp_neg, neg_zero, neg_neg]
    rw [hneg, intervalIntegral.integral_of_le hη.le]
    ring
  unfold OMA.S_mo_349191.gaussianMoment
  rw [hsplit, hcov, hpt]
  change _ * _ * (∫ x in -η..η, h x) = _
  rw [hsym]
  have h2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hq : 0 < Real.sqrt 2 := by positivity
  rw [h2]
  field_simp
  linear_combination (-1 * ∫ x in Ioc 0 η, h x) * hsq
