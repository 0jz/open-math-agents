import OMAStatements.S_mo_320541
import Mathlib

open scoped ContDiff

theorem xlogx_gt (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) : x - 1 < x * Real.log x := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) (fun h => hx1 (inv_eq_one.mp h))
  rw [Real.log_inv] at h
  have h2 : 1 - x⁻¹ < Real.log x := by linarith
  have h3 : x * (1 - x⁻¹) < x * Real.log x := mul_lt_mul_of_pos_left h2 hx
  have h4 : x * (1 - x⁻¹) = x - 1 := by field_simp
  linarith

theorem scale_lemma (f : ℝ → ℝ) (hf : OMA.S_mo_320541.PositivePeriodic f) (c : ℝ) (hc : 0 < c) :
    OMA.S_mo_320541.PositivePeriodic (fun x => c * f x) ∧
    OMA.S_mo_320541.mass (fun x => c * f x) = c ^ 2 * OMA.S_mo_320541.mass f ∧
    OMA.S_mo_320541.energy (fun x => c * f x) =
      c ^ 2 * OMA.S_mo_320541.energy f - c ^ 2 * Real.log c * OMA.S_mo_320541.mass f := by
  obtain ⟨hsm, hper, hpos⟩ := hf
  have hcont : Continuous f := hsm.continuous
  have hmass : OMA.S_mo_320541.mass (fun x => c * f x) = c ^ 2 * OMA.S_mo_320541.mass f := by
    show ∫ x in (0:ℝ)..1, (c * f x) ^ 2 = c ^ 2 * ∫ x in (0:ℝ)..1, f x ^ 2
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show (c * f x) ^ 2 = c ^ 2 * f x ^ 2
    ring
  refine ⟨⟨contDiff_const.mul hsm, fun x => ?_, fun x => mul_pos hc (hpos x)⟩, hmass, ?_⟩
  · show c * f (x + 1) = c * f x
    rw [hper x]
  have hderiv : ∀ x, deriv (fun y => c * f y) x = c * deriv f x := fun x =>
    deriv_const_mul c ((hsm.differentiable (by simp)).differentiableAt)
  have h1 : ∫ x in (0:ℝ)..1, (deriv (fun y => c * f y) x) ^ 2
      = c ^ 2 * ∫ x in (0:ℝ)..1, (deriv f x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show (deriv (fun y => c * f y) x) ^ 2 = c ^ 2 * (deriv f x) ^ 2
    rw [hderiv]
    ring
  have hlogc : Continuous (fun x => f x ^ 2 * Real.log (f x)) :=
    (hcont.pow 2).mul (hcont.log fun x => (hpos x).ne')
  have h2 : ∫ x in (0:ℝ)..1, (c * f x) ^ 2 * Real.log (c * f x)
      = c ^ 2 * Real.log c * (∫ x in (0:ℝ)..1, f x ^ 2)
        + c ^ 2 * ∫ x in (0:ℝ)..1, f x ^ 2 * Real.log (f x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      show (c * f x) ^ 2 * Real.log (c * f x)
        = c ^ 2 * Real.log c * f x ^ 2 + c ^ 2 * (f x ^ 2 * Real.log (f x))
      rw [Real.log_mul hc.ne' (hpos x).ne']
      ring
    · exact ((hcont.pow 2).const_mul _).intervalIntegrable _ _
    · exact (hlogc.const_mul _).intervalIntegrable _ _
  show (∫ x in (0:ℝ)..1, (deriv (fun y => c * f y) x) ^ 2)
      - (∫ x in (0:ℝ)..1, (c * f x) ^ 2 * Real.log (c * f x))
    = c ^ 2 * ((∫ x in (0:ℝ)..1, (deriv f x) ^ 2) - ∫ x in (0:ℝ)..1, f x ^ 2 * Real.log (f x))
      - c ^ 2 * Real.log c * ∫ x in (0:ℝ)..1, f x ^ 2
  rw [h1, h2]
  ring

theorem mass_pos' (f : ℝ → ℝ) (hf : OMA.S_mo_320541.PositivePeriodic f) :
    0 < OMA.S_mo_320541.mass f := by
  show 0 < ∫ x in (0:ℝ)..1, f x ^ 2
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((hf.1.continuous.pow 2).intervalIntegrable _ _) (fun x => pow_pos (hf.2.2 x) 2) zero_lt_one

theorem scaled_pair (f g : ℝ → ℝ) (hf : OMA.S_mo_320541.PositivePeriodic f)
    (hg : OMA.S_mo_320541.PositivePeriodic g) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    OMA.S_mo_320541.PositivePeriodic (fun x => √p * f x) ∧
    OMA.S_mo_320541.PositivePeriodic (fun x => √q * g x) ∧
    OMA.S_mo_320541.mass (fun x => √p * f x) + OMA.S_mo_320541.mass (fun x => √q * g x)
      = p * OMA.S_mo_320541.mass f + q * OMA.S_mo_320541.mass g ∧
    OMA.S_mo_320541.energy (fun x => √p * f x) + OMA.S_mo_320541.energy (fun x => √q * g x)
      = p * OMA.S_mo_320541.energy f + q * OMA.S_mo_320541.energy g
        - p * Real.log p / 2 * OMA.S_mo_320541.mass f
        - q * Real.log q / 2 * OMA.S_mo_320541.mass g := by
  obtain ⟨a1, a2, a3⟩ := scale_lemma f hf (√p) (Real.sqrt_pos.mpr hp)
  obtain ⟨b1, b2, b3⟩ := scale_lemma g hg (√q) (Real.sqrt_pos.mpr hq)
  refine ⟨a1, b1, ?_, ?_⟩
  · rw [a2, b2, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  · rw [a3, b3, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le, Real.log_sqrt hp.le, Real.log_sqrt hq.le]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_320541.main := by
  intro f g hf hg hm
  have hmf := mass_pos' f hf
  have hmg := mass_pos' g hg
  obtain ⟨hu1, hv1, hm1, he1⟩ := scaled_pair f g hf hg
    (1 + OMA.S_mo_320541.mass g / 2) (1 - OMA.S_mo_320541.mass f / 2)
    (by linarith) (by linarith)
  obtain ⟨hu2, hv2, hm2, he2⟩ := scaled_pair f g hf hg
    (1 - OMA.S_mo_320541.mass g / 2) (1 + OMA.S_mo_320541.mass f / 2)
    (by linarith) (by linarith)
  have S1 := xlogx_gt (1 + OMA.S_mo_320541.mass g / 2) (by linarith) (by intro h; linarith)
  have S2 := xlogx_gt (1 - OMA.S_mo_320541.mass g / 2) (by linarith) (by intro h; linarith)
  have S3 := xlogx_gt (1 - OMA.S_mo_320541.mass f / 2) (by linarith) (by intro h; linarith)
  have S4 := xlogx_gt (1 + OMA.S_mo_320541.mass f / 2) (by linarith) (by intro h; linarith)
  have T1 := mul_pos hmf (show 0 < (1 + OMA.S_mo_320541.mass g / 2)
      * Real.log (1 + OMA.S_mo_320541.mass g / 2) + (1 - OMA.S_mo_320541.mass g / 2)
      * Real.log (1 - OMA.S_mo_320541.mass g / 2) by linarith)
  have T2 := mul_pos hmg (show 0 < (1 - OMA.S_mo_320541.mass f / 2)
      * Real.log (1 - OMA.S_mo_320541.mass f / 2) + (1 + OMA.S_mo_320541.mass f / 2)
      * Real.log (1 + OMA.S_mo_320541.mass f / 2) by linarith)
  have hmass1 : OMA.S_mo_320541.mass (fun x => √(1 + OMA.S_mo_320541.mass g / 2) * f x)
      + OMA.S_mo_320541.mass (fun x => √(1 - OMA.S_mo_320541.mass f / 2) * g x) = 1 := by
    rw [hm1]
    linarith
  have hmass2 : OMA.S_mo_320541.mass (fun x => √(1 - OMA.S_mo_320541.mass g / 2) * f x)
      + OMA.S_mo_320541.mass (fun x => √(1 + OMA.S_mo_320541.mass f / 2) * g x) = 1 := by
    rw [hm2]
    linarith
  rcases lt_or_ge (OMA.S_mo_320541.energy (fun x => √(1 + OMA.S_mo_320541.mass g / 2) * f x)
      + OMA.S_mo_320541.energy (fun x => √(1 - OMA.S_mo_320541.mass f / 2) * g x))
      (OMA.S_mo_320541.energy f + OMA.S_mo_320541.energy g) with h | h
  · exact ⟨_, _, hu1, hv1, hmass1, h⟩
  · refine ⟨_, _, hu2, hv2, hmass2, ?_⟩
    rw [he1] at h
    rw [he2]
    linarith
