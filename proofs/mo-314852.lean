import OMAStatements.S_mo_314852

open Set Filter MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_314852

def quad (x : ℝ) : ℝ := x * (1 - x)

lemma quad_d (c x : ℝ) : HasDerivAt (fun y => c * quad y) (c * (1 - 2 * x)) x := by
  have h := ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).const_mul c
  change HasDerivAt (fun y => c * quad y) (c * (1 * (1 - x) + x * (0 - 1))) x at h
  convert h using 1
  ring

lemma quad_weight : LinearlyVanishingWeight quad := by
  refine ⟨fun x hx => mul_pos hx.1 (sub_pos.mpr hx.2), by norm_num [quad],
    by norm_num [quad], 1, -1, by norm_num, by norm_num, ?_, ?_⟩
  · simpa using (quad_d 1 0).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  · simpa only [one_mul, show (1 : ℝ) - 2 * 1 = -1 by norm_num] using
      (quad_d 1 1).hasDerivWithinAt (s := Icc (0 : ℝ) 1)

lemma quad_smooth : ContDiff ℝ 2 quad := by
  exact contDiff_id.mul (contDiff_const.sub contDiff_id)

lemma quad_second (c : ℝ) {x : ℝ} (hx : x ∈ Ω) :
    iteratedDerivWithin 2 (fun y => c * quad y) Ω x = -2 * c := by
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
  have h : deriv (fun y => c * quad y) = fun y => c * (1 - 2 * y) :=
    funext fun y => (quad_d c y).deriv
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, h]
  have h' := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ))).const_mul c
  change HasDerivAt (fun y : ℝ => c * (1 - 2 * y)) (c * (0 - 2 * 1)) x at h'
  convert h'.deriv using 1
  ring

lemma quad_pair (k : ℝ) : PrincipalPair quad (fun _ => 1) k (2*k)
    (fun _ => 1) (fun x => 6 * quad x) := by
  simp only [PrincipalPair, mul_one]
  have hv : ContDiff ℝ 2 (fun x => 6 * quad x) := contDiff_const.mul quad_smooth
  refine ⟨continuousOn_const, quad_smooth.contDiffOn, hv.contDiffOn,
    quad_smooth.continuous.continuousOn, hv.continuous.continuousOn,
    by norm_num [quad], by norm_num [quad], by norm_num [quad], by norm_num [quad], ?_⟩
  intro x hx
  have hw : iteratedDerivWithin 2 quad Ω x = -2 := by
    simpa using quad_second 1 hx
  have hp (y : ℝ) : derivWithin (fun _ : ℝ => (1 : ℝ)) Ω y = 0 :=
    congrFun (derivWithin_fun_const Ω (1 : ℝ)) y
  have hz : derivWithin (fun _ : ℝ => (0 : ℝ)) Ω x = 0 :=
    congrFun (derivWithin_fun_const Ω (0 : ℝ)) x
  refine ⟨zero_lt_one, mul_pos (by norm_num) (quad_weight.1 x hx), ?_, ?_⟩
  · simp only [hp, mul_zero, hz, sub_zero, hw]
    ring
  · simp only [hp, mul_zero, zero_mul, add_zero, quad_second 6 hx]
    ring

lemma quad_integral_one : (∫ _x : Ω, (1 : ℝ) ∂omegaVolume) = 1 := by
  unfold omegaVolume
  rw [integral_subtype_comap measurableSet_Ioo (fun _ : ℝ => (1 : ℝ))]
  simp

lemma quad_integral_poly : (∫ x in Ω, 6 * quad x) = 1 := by
  have hc : Continuous (fun x => 6 * quad x) := continuous_const.mul quad_smooth.continuous
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => 3 * y^2 - 2 * y^3) (6 * quad x) x := by
    have h := (((hasDerivAt_id x).pow 2).const_mul (3 : ℝ)).sub
      (((hasDerivAt_id x).pow 3).const_mul (2 : ℝ))
    change HasDerivAt (fun y : ℝ => 3 * y^2 - 2 * y^3) _ x at h
    convert h using 1
    simp [quad]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun x _ => hd x) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hi
  convert hi using 1
  norm_num

lemma quad_mass : IsProbabilityMeasure (eigenMeasure (fun _ => 1) (fun x => 6 * quad x)) := by
  constructor
  simp only [eigenMeasure, one_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : (∫ x : Ω, 6 * quad x ∂omegaVolume) = 1 := by
    unfold omegaVolume
    rw [integral_subtype_comap measurableSet_Ioo (fun x => 6 * quad x)]
    exact quad_integral_poly
  have hfi : Integrable (fun x : Ω => 6 * quad x) omegaVolume := by
    by_contra hn
    rw [integral_undef hn] at hi
    exact zero_ne_one hi
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    (Eventually.of_forall fun x : Ω => (mul_pos (by norm_num) (quad_weight.1 x x.2)).le), hi, ENNReal.ofReal_one]

lemma quad_no_ldp (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ HasPotentialLDP (fun _ => μ) (fun _ => 1) := by
  intro h
  have h' := h.2 univ isClosed_univ
  have hr : ((fun _ : Ω => ((1 : ℝ) : EReal)) '' univ) = {((1 : ℝ) : EReal)} := by
    have : Nonempty Ω := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
    simp
  simp only [measure_univ, ENNReal.log_one, mul_zero, hr, sInf_singleton, limsup_const] at h'
  exact (not_le_of_gt (by norm_num : -((1 : ℝ) : EReal) < 0)) h'

end OMA.S_mo_314852

open OMA.S_mo_314852

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314852.main) := by
  intro h
  have := quad_mass
  apply quad_no_ldp (eigenMeasure (fun _ => 1) (fun x => 6 * quad x))
  exact h quad (fun _ => 1) (fun k => 2 * k) (fun _ _ => 1)
    (fun _ x => 6 * quad x) quad_weight contDiffOn_const
    (fun k _ => ⟨quad_pair k, quad_integral_one, quad_mass⟩)
