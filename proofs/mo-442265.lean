import OMAStatements.S_mo_442265
import Mathlib

namespace OMA.W266
open MeasureTheory
open scoped RealInnerProductSpace

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def gr (a b r : ℝ) : ℝ := Real.log 32 - 2 * Real.log (a + b * r ^ 2)

lemma exp_gr (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (gr a b r) = 32 / (a + b * r ^ 2) ^ 2 := by
  have hpos : 0 < a + b * r ^ 2 := by positivity
  unfold gr
  rw [Real.exp_sub, Real.exp_log (by norm_num), two_mul, Real.exp_add, Real.exp_log hpos]
  ring

lemma hasF (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : E2) :
    HasFDerivAt (fun y : E2 => gr a b ‖y‖)
      ((-(4 * b) / (a + b * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpos : 0 < a + b * ‖x‖ ^ 2 := by positivity
  have h2 : HasFDerivAt (fun y : E2 => a + b * ‖y‖ ^ 2) (b • (2 • innerSL ℝ x)) x :=
    (h1.const_mul b).const_add a
  have h3 := h2.log hpos.ne'
  have h4 := (h3.const_mul 2).const_sub (Real.log 32)
  have e : ((-(4 * b) / (a + b * ‖x‖ ^ 2)) • innerSL ℝ x : E2 →L[ℝ] ℝ) =
      -((2 : ℝ) • (a + b * ‖x‖ ^ 2)⁻¹ • b • 2 • (innerSL ℝ) x) := by
    ext v
    simp
    field_simp
    ring
  rw [e]
  show HasFDerivAt (fun y : E2 => Real.log 32 - 2 * Real.log (a + b * ‖y‖ ^ 2)) _ x
  exact h4

lemma fd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : E2) (i : Fin 2) :
    fderiv ℝ (fun y : E2 => gr a b ‖y‖) x (EuclideanSpace.single i (1 : ℝ)) =
      -(4 * b) / (a + b * ‖x‖ ^ 2) * x i := by
  rw [(hasF a b ha hb x).fderiv]
  simp [EuclideanSpace.inner_single_right]

lemma nsq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma lap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : E2) :
    OMA.S_mo_442265.laplacian (fun y : E2 => gr a b ‖y‖) x =
      -(8 * a * b) / (a + b * ‖x‖ ^ 2) ^ 2 := by
  unfold OMA.S_mo_442265.laplacian
  have hpos : 0 < a + b * ‖x‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : E2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E2 => a + b * ‖y‖ ^ 2) (b • (2 • innerSL ℝ x)) x :=
    (h1.const_mul b).const_add a
  have key : ∀ i : Fin 2, fderiv ℝ (fun y : E2 => fderiv ℝ (fun y : E2 => gr a b ‖y‖) y
      (EuclideanSpace.single i (1 : ℝ))) x (EuclideanSpace.single i (1 : ℝ)) =
      8 * b ^ 2 * x i ^ 2 / (a + b * ‖x‖ ^ 2) ^ 2 - 4 * b / (a + b * ‖x‖ ^ 2) := by
    intro i
    have e : (fun y : E2 => fderiv ℝ (fun y : E2 => gr a b ‖y‖) y
        (EuclideanSpace.single i (1 : ℝ))) = fun y : E2 => -(4 * b) / (a + b * ‖y‖ ^ 2) * y i :=
      funext (fun y => fd a b ha hb y i)
    rw [e]
    have hp : HasFDerivAt (fun y : E2 => y i) (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt
    have hinv : HasFDerivAt (fun y : E2 => (a + b * ‖y‖ ^ 2)⁻¹)
        ((-((a + b * ‖x‖ ^ 2) ^ 2)⁻¹) • (b • (2 • innerSL ℝ x))) x :=
      (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x h2
    have h5 := (hinv.const_mul (-(4 * b))).mul hp
    have e2 : (fun y : E2 => -(4 * b) / (a + b * ‖y‖ ^ 2) * y i) =
        fun y : E2 => -(4 * b) * (a + b * ‖y‖ ^ 2)⁻¹ * y i := by
      funext y; rw [div_eq_mul_inv]
    have h5' : HasFDerivAt (fun y : E2 => -(4 * b) * (a + b * ‖y‖ ^ 2)⁻¹ * y i) _ x := h5
    rw [e2, h5'.fderiv]
    simp [EuclideanSpace.inner_single_right]
    field_simp
    ring
  rw [Fin.sum_univ_two, key 0, key 1]
  have := nsq x
  field_simp
  nlinarith

lemma volreal : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
  simp [Measure.real, Real.pi_pos.le]

lemma ftc (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∫ t in (0 : ℝ)..r, t * Real.exp (gr a b t) = 16 * r ^ 2 / (a * (a + b * r ^ 2)) := by
  have hd : ∀ t ∈ Set.uIcc 0 r, HasDerivAt (fun t : ℝ => -16 / b * (a + b * t ^ 2)⁻¹)
      (t * Real.exp (gr a b t)) t := by
    intro t _
    have hpos : 0 < a + b * t ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => a + b * t ^ 2) (b * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul b).const_add a
      simpa using this
    have h2 := (h1.fun_inv hpos.ne').const_mul (-16 / b)
    rw [exp_gr a b t ha hb]
    have e : t * (32 / (a + b * t ^ 2) ^ 2) =
        -16 / b * (-(b * (2 * t)) / (a + b * t ^ 2) ^ 2) := by
      field_simp
      ring
    rw [e]
    exact h2
  have hc : Continuous (fun t : ℝ => t * Real.exp (gr a b t)) := by
    have : (fun t : ℝ => t * Real.exp (gr a b t)) = fun t => t * (32 / (a + b * t ^ 2) ^ 2) :=
      funext (fun t => by rw [exp_gr a b t ha hb])
    rw [this]
    refine continuous_id.mul (continuous_const.div (by fun_prop) (fun t => ?_))
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have hpos : 0 < a + b * r ^ 2 := by positivity
  field_simp
  ring

lemma ball_int (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∫ x in Metric.ball (0 : E2) r, Real.exp (gr a b ‖x‖) =
      32 * Real.pi * r ^ 2 / (a * (a + b * r ^ 2)) := by
  have e1 : (Metric.ball (0 : E2) r).indicator (fun x => Real.exp (gr a b ‖x‖)) =
      fun x : E2 => (Set.Iio r).indicator (fun t => Real.exp (gr a b t)) ‖x‖ := by
    funext x
    simp [Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [← integral_indicator measurableSet_ball, e1,
    integral_fun_norm_addHaar volume (fun t => (Set.Iio r).indicator (fun t => Real.exp (gr a b t)) t),
    volreal]
  have e2 : (fun y : ℝ => y ^ (Module.finrank ℝ E2 - 1) •
      (Set.Iio r).indicator (fun t => Real.exp (gr a b t)) y) =
      (Set.Iio r).indicator (fun t => t * Real.exp (gr a b t)) := by
    funext y
    by_cases h : y < r <;> simp [Set.indicator, h]
  rw [e2, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, ftc a b r ha hb hr]
  have hpos : 0 < a + b * r ^ 2 := by positivity
  simp
  field_simp
  ring

lemma sph_int (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    OMA.S_mo_442265.sphereIntegral (n := 2) r
      (fun x => ‖fderiv ℝ (fun y : E2 => gr a b ‖y‖) x‖) =
      8 * Real.pi * b * r ^ 2 / (a + b * r ^ 2) := by
  unfold OMA.S_mo_442265.sphereIntegral
  have hpos : 0 < a + b * r ^ 2 := by positivity
  have e : ∀ u : Metric.sphere (0 : E2) 1,
      ‖fderiv ℝ (fun y : E2 => gr a b ‖y‖) (r • (u : E2))‖ = 4 * b * r / (a + b * r ^ 2) := by
    intro u
    have hu : ‖(u : E2)‖ = 1 := by simpa using u.2
    have hn : ‖r • (u : E2)‖ = r := by rw [norm_smul, hu, Real.norm_of_nonneg hr.le, mul_one]
    rw [(hasF a b ha hb _).fderiv, norm_smul, innerSL_apply_norm, hn, Real.norm_eq_abs,
      abs_of_neg (by apply div_neg_of_neg_of_pos <;> linarith [mul_pos (by norm_num : (0:ℝ) < 4) hb])]
    field_simp
  simp_rw [e]
  rw [integral_const, Measure.toSphere_real_apply_univ, volreal]
  simp
  field_simp
  ring

lemma cd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y : E2 => gr a b ‖y‖) := by
  unfold gr
  have h : ContDiff ℝ n (fun y : E2 => a + b * ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  exact contDiff_const.sub (contDiff_const.mul (h.log (fun y => by positivity)))

lemma anti (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : AntitoneOn (gr a b) (Set.Icc 0 1) := by
  intro r hr s hs hrs
  unfold gr
  have h1 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr.1 hrs 2
  have h2 : b * r ^ 2 ≤ b * s ^ 2 := mul_le_mul_of_nonneg_left h1 hb.le
  have : Real.log (a + b * r ^ 2) ≤ Real.log (a + b * s ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

lemma key : ¬ (type_of% @OMA.S_mo_442265.main) := by
  intro h
  have H := h 2 le_rfl 1 one_pos (gr 4 1) (gr 1 4)
  dsimp only at H
  have a1 : ContDiffOn ℝ 2 (fun x : E2 => gr 4 1 ‖x‖) (Metric.ball 0 1) :=
    (cd 4 1 (by norm_num) (by norm_num) 2).contDiffOn
  have a2 : ContinuousOn (fun x : E2 => gr 4 1 ‖x‖) (Metric.closedBall 0 1) :=
    (cd 4 1 (by norm_num) (by norm_num) 0).continuous.continuousOn
  have a3 := anti 4 1 (by norm_num) (by norm_num)
  have a4 : ∀ x ∈ Metric.ball (0 : E2) 1,
      OMA.S_mo_442265.laplacian (fun x : E2 => gr 4 1 ‖x‖) x + Real.exp (gr 4 1 ‖x‖) = 0 := by
    intro x _
    rw [lap 4 1 (by norm_num) (by norm_num), exp_gr 4 1 _ (by norm_num) (by norm_num)]
    ring
  have b1 : ContDiffOn ℝ 1 (fun x : E2 => gr 1 4 ‖x‖) (Metric.ball 0 1) :=
    (cd 1 4 (by norm_num) (by norm_num) 1).contDiffOn
  have b2 : ContinuousOn (fun x : E2 => gr 1 4 ‖x‖) (Metric.closedBall 0 1) :=
    (cd 1 4 (by norm_num) (by norm_num) 0).continuous.continuousOn
  have b3 := anti 1 4 (by norm_num) (by norm_num)
  have b4 : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      OMA.S_mo_442265.sphereIntegral (n := 2) r
        (fun x => ‖fderiv ℝ (fun y : E2 => gr 1 4 ‖y‖) x‖) ≤
      ∫ x in Metric.ball (0 : E2) r, Real.exp (gr 1 4 ‖x‖) := by
    intro r hr
    rw [sph_int 1 4 r (by norm_num) (by norm_num) hr.1,
      ball_int 1 4 r (by norm_num) (by norm_num) hr.1]
    apply le_of_eq
    ring
  have b5 : gr 1 4 1 = gr 4 1 1 := by unfold gr; norm_num
  rcases H a1 a2 a3 a4 b1 b2 b3 b4 b5 with H1 | H2
  · have := H1 (1 / 2) ⟨by norm_num, by norm_num⟩
    unfold gr at this
    have e1 : (1 : ℝ) + 4 * (1 / 2) ^ 2 = 2 := by norm_num
    have e2 : (4 : ℝ) + 1 * (1 / 2) ^ 2 = 17 / 4 := by norm_num
    rw [e1, e2] at this
    have : Real.log 2 < Real.log (17 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · rw [ball_int 1 4 1 (by norm_num) (by norm_num) one_pos,
      ball_int 4 1 1 (by norm_num) (by norm_num) one_pos] at H2
    have e1 : (32 * Real.pi * 1 ^ 2 / (1 * (1 + 4 * 1 ^ 2)) : ℝ) = 32 / 5 * Real.pi := by ring
    have e2 : (32 * Real.pi * 1 ^ 2 / (4 * (4 + 1 * 1 ^ 2)) : ℝ) = 8 / 5 * Real.pi := by ring
    rw [e1, e2] at H2
    linarith [Real.pi_pos]

end OMA.W266

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442265.main) := OMA.W266.key
