import OMAStatements.S_mo_159109
import Mathlib

open MeasureTheory

private noncomputable def uVal (p : OMA.S_mo_159109.State 2) (t : ℝ) : ℝ :=
  max 0 ((Real.sqrt |p 0| - max 0 (p 1)) * Real.exp (t / 2) + max 0 (p 1) * Real.exp (-t))

private noncomputable def fVec (p : OMA.S_mo_159109.State 2) : OMA.S_mo_159109.State 2 :=
  ![p 0 - 3 * max 0 (p 1) * Real.sign (p 0) * Real.sqrt |p 0|, -p 1]

private noncomputable def flowVec (p : OMA.S_mo_159109.State 2) (t : ℝ) :
    OMA.S_mo_159109.State 2 :=
  ![Real.sign (p 0) * (uVal p t) ^ 2, p 1 * Real.exp (-t)]

private lemma rsign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma mul_rsign_eq_abs (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · simp
  · rw [Real.sign_of_pos h]; norm_num

private lemma sign_mul_pos_sq {x u : ℝ} (hu : 0 < u) :
    Real.sign (Real.sign x * u ^ 2) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h]
    have hneg : (-1 : ℝ) * u ^ 2 < 0 := by nlinarith
    exact Real.sign_of_neg hneg
  · simp
  · rw [Real.sign_of_pos h]
    have hpos : (1 : ℝ) * u ^ 2 > 0 := by nlinarith
    exact Real.sign_of_pos hpos

private lemma sqrt_abs_sign_mul_sq {x u : ℝ} (hx : x ≠ 0) (hu : 0 ≤ u) :
    Real.sqrt |Real.sign x * u ^ 2| = u := by
  have h1 : |Real.sign x| = 1 := by
    rcases lt_or_gt_of_ne hx with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  rw [abs_mul, h1, one_mul, abs_of_nonneg (sq_nonneg u), Real.sqrt_sq hu]

private lemma uVal_eq_zero_of_p0_zero {p : OMA.S_mo_159109.State 2} {t : ℝ}
    (hp : p 0 = 0) (ht : 0 ≤ t) : uVal p t = 0 := by
  unfold uVal
  rw [hp, abs_zero, Real.sqrt_zero, zero_sub]
  have hexp : Real.exp (-t) ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
  have hm : 0 ≤ max 0 (p 1) := le_max_left _ _
  have hle : -max 0 (p 1) * Real.exp (t / 2) + max 0 (p 1) * Real.exp (-t) ≤ 0 := by nlinarith
  exact max_eq_left hle

private lemma hasDerivAt_max_zero_sq (z : ℝ) :
    HasDerivAt (fun x : ℝ => (max (0 : ℝ) x) ^ 2) (2 * max 0 z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hev : (fun x : ℝ => (max (0 : ℝ) x) ^ 2) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hz] with x hx
      rw [max_eq_left (le_of_lt hx)]
      ring
    have h := (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
    rw [max_eq_left hz.le, mul_zero]
    exact h
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [sub_zero, max_self, zero_pow (by norm_num : 2 ≠ 0), smul_zero,
      Real.norm_eq_abs, abs_pow]
    have hle : |max (0 : ℝ) x| ≤ |x| := by
      by_cases hx0 : 0 ≤ x
      · rw [max_eq_right hx0, abs_of_nonneg hx0]
      · push Not at hx0
        rw [max_eq_left hx0.le, abs_zero]
        exact abs_nonneg x
    nlinarith [abs_nonneg (max (0 : ℝ) x), abs_nonneg x]
  · have hev : (fun x : ℝ => (max (0 : ℝ) x) ^ 2) =ᶠ[nhds z] (fun x => x ^ 2) := by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      rw [max_eq_right (le_of_lt hx)]
    have h := (hasDerivAt_pow 2 z).congr_of_eventuallyEq hev
    rw [max_eq_right hz.le]
    simpa using h

private lemma continuousOn_flowVec :
    ContinuousOn (Function.uncurry flowVec) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · intro q₀ hq₀
    change ContinuousWithinAt
      (fun q : OMA.S_mo_159109.State 2 × ℝ => (Function.uncurry flowVec q) 0)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) q₀
    have hu_cont : Continuous (fun q : OMA.S_mo_159109.State 2 × ℝ => uVal q.1 q.2) := by
      unfold uVal
      fun_prop
    rcases lt_trichotomy (q₀.1 0) 0 with hneg | hzero | hpos
    · have hopen : IsOpen {q : OMA.S_mo_159109.State 2 × ℝ | q.1 0 < 0} :=
        isOpen_lt (by fun_prop) continuous_const
      have hev : (fun q : OMA.S_mo_159109.State 2 × ℝ => (Function.uncurry flowVec q) 0) =ᶠ[nhds q₀]
          (fun q => -(uVal q.1 q.2) ^ 2) := by
        filter_upwards [hopen.mem_nhds hneg] with q hq
        simp only [Function.uncurry, flowVec, Matrix.cons_val_zero, Real.sign_of_neg hq]
        ring
      exact ((hu_cont.pow 2).neg.continuousAt.congr hev.symm).continuousWithinAt
    · have hval : (Function.uncurry flowVec q₀) 0 = 0 := by
        simp [Function.uncurry, flowVec, hzero]
      have hu0 : uVal q₀.1 q₀.2 = 0 := uVal_eq_zero_of_p0_zero hzero hq₀.2
      rw [ContinuousWithinAt, hval]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero
        (g := fun q : OMA.S_mo_159109.State 2 × ℝ => (uVal q.1 q.2) ^ 2)
        (fun _ => norm_nonneg _) (fun q => ?_) ?_
      · simp only [Function.uncurry, flowVec, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul,
          abs_pow]
        have h1 : |Real.sign (q.1 0)| ≤ 1 := abs_sign_le_one (q.1 0)
        rw [sq_abs]
        nlinarith [sq_nonneg (uVal q.1 q.2)]
      · have ht : Filter.Tendsto (fun q : OMA.S_mo_159109.State 2 × ℝ => (uVal q.1 q.2) ^ 2)
            (nhdsWithin q₀ (Set.univ ×ˢ Set.Ici (0 : ℝ))) (nhds ((uVal q₀.1 q₀.2) ^ 2)) :=
          (hu_cont.pow 2).continuousAt.continuousWithinAt
        simpa [hu0] using ht
    · have hopen : IsOpen {q : OMA.S_mo_159109.State 2 × ℝ | 0 < q.1 0} :=
        isOpen_lt continuous_const (by fun_prop)
      have hev : (fun q : OMA.S_mo_159109.State 2 × ℝ => (Function.uncurry flowVec q) 0) =ᶠ[nhds q₀]
          (fun q => (uVal q.1 q.2) ^ 2) := by
        filter_upwards [hopen.mem_nhds hpos] with q hq
        simp only [Function.uncurry, flowVec, Matrix.cons_val_zero, Real.sign_of_pos hq]
        ring
      exact ((hu_cont.pow 2).continuousAt.congr hev.symm).continuousWithinAt
  · have hcont : Continuous (fun q : OMA.S_mo_159109.State 2 × ℝ => q.1 1 * Real.exp (-q.2)) := by
      fun_prop
    exact hcont.continuousOn

private lemma flowVec_zero (p : OMA.S_mo_159109.State 2) : flowVec p 0 = p := by
  ext i
  fin_cases i
  · change flowVec p 0 0 = p 0
    simp only [flowVec, Matrix.cons_val_zero, uVal, zero_div, neg_zero, Real.exp_zero, mul_one,
      sub_add_cancel, max_eq_right (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    exact rsign_mul_abs (p 0)
  · change flowVec p 0 1 = p 1
    simp [flowVec]

private lemma flowVec_add (p : OMA.S_mo_159109.State 2) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flowVec (flowVec p s) t = flowVec p (s + t) := by
  ext i
  fin_cases i
  · change flowVec (flowVec p s) t 0 = flowVec p (s + t) 0
    simp only [flowVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    set m : ℝ := max 0 (p 1)
    set r : ℝ := Real.sqrt |p 0|
    set vs : ℝ := (r - m) * Real.exp (s / 2) + m * Real.exp (-s)
    have hm_nonneg : 0 ≤ m := le_max_left _ _
    have hm_exp : max 0 (p 1 * Real.exp (-s)) = m * Real.exp (-s) := by
      have he : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
      simpa [m] using (max_mul_of_nonneg (0 : ℝ) (p 1) he).symm
    by_cases hvs : vs ≤ 0
    · have hus : uVal p s = 0 := max_eq_left hvs
      have hrm : r - m ≤ 0 := by
        have h1 : m * Real.exp (-s) ≥ 0 := mul_nonneg hm_nonneg (Real.exp_pos _).le
        have h2 : (r - m) * Real.exp (s / 2) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_left h2 (Real.exp_pos _)
      have hvst : (r - m) * Real.exp ((s + t) / 2) + m * Real.exp (-(s + t)) ≤ 0 := by
        have h1 : Real.exp ((s + t) / 2) = Real.exp (s / 2) * Real.exp (t / 2) := by
          rw [add_div, Real.exp_add]
        have h2 : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
          rw [neg_add, Real.exp_add]
        have h3 : Real.exp (-t) ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr (by linarith)
        have h4 : (r - m) * Real.exp (s / 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hrm (Real.exp_pos _).le
        have h5 : (r - m) * Real.exp (s / 2) * Real.exp (t / 2) ≤
            (r - m) * Real.exp (s / 2) * Real.exp (-t) := by nlinarith
        have h6 : vs * Real.exp (-t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hvs (Real.exp_pos _).le
        rw [h1, h2]
        nlinarith
      have hust : uVal p (s + t) = 0 := max_eq_left hvst
      simp [hus, hust]
    · push Not at hvs
      have hus : uVal p s = vs := max_eq_right hvs.le
      have hp0 : p 0 ≠ 0 := by
        intro hp0
        have := uVal_eq_zero_of_p0_zero hp0 hs
        linarith
      rw [hus, sign_mul_pos_sq hvs]
      congr 1
      have hsq : Real.sqrt |Real.sign (p 0) * vs ^ 2| = vs :=
        sqrt_abs_sign_mul_sq hp0 hvs.le
      have hu_eq : uVal ![Real.sign (p 0) * vs ^ 2, p 1 * Real.exp (-s)] t = uVal p (s + t) := by
        unfold uVal
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hsq, hm_exp]
        congr 1
        have h1 : Real.exp ((s + t) / 2) = Real.exp (s / 2) * Real.exp (t / 2) := by
          rw [add_div, Real.exp_add]
        have h2 : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
          rw [neg_add, Real.exp_add]
        rw [h1, h2]
        dsimp only [vs, m, r]
        ring
      rw [hu_eq]
  · change flowVec (flowVec p s) t 1 = flowVec p (s + t) 1
    simp only [flowVec, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring

private lemma hasDerivWithinAt_flowVec (p : OMA.S_mo_159109.State 2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (flowVec p) (fVec (flowVec p t)) (Set.Ici 0) t := by
  apply HasDerivAt.hasDerivWithinAt
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · set m : ℝ := max 0 (p 1)
    set r : ℝ := Real.sqrt |p 0|
    let v : ℝ → ℝ := fun τ => (r - m) * Real.exp (τ / 2) + m * Real.exp (-τ)
    have hv : HasDerivAt v ((r - m) * (Real.exp (t / 2) * (1 / 2)) + m * (-Real.exp (-t))) t := by
      have h1 : HasDerivAt (fun τ : ℝ => τ / 2) (1 / 2) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((2 : ℝ)⁻¹)
      have h2 : HasDerivAt (fun τ : ℝ => Real.exp (τ / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
        have h := (Real.hasDerivAt_exp (t / 2)).comp t h1
        simpa [Function.comp_def] using h
      have h3 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        simpa [Function.comp_def] using h
      exact (h2.const_mul (r - m)).add (h3.const_mul m)
    have hcomp := (hasDerivAt_max_zero_sq (v t)).comp t hv
    have hscaled := hcomp.const_mul (Real.sign (p 0))
    have hfn : (fun τ => Real.sign (p 0) * ((fun x : ℝ => (max (0 : ℝ) x) ^ 2) ∘ v) τ) =
        fun τ => flowVec p τ 0 := by
      ext τ
      rfl
    rw [hfn] at hscaled
    have hderiv_eq :
        Real.sign (p 0) * (2 * max 0 (v t) *
          ((r - m) * (Real.exp (t / 2) * (1 / 2)) + m * -Real.exp (-t))) =
        fVec (flowVec p t) 0 := by
      simp only [fVec, flowVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hm_exp : max 0 (p 1 * Real.exp (-t)) = m * Real.exp (-t) := by
        simpa [m] using (max_mul_of_nonneg (0 : ℝ) (p 1) (Real.exp_pos (-t)).le).symm
      rw [hm_exp]
      change Real.sign (p 0) * (2 * uVal p t *
          ((r - m) * (Real.exp (t / 2) * (1 / 2)) + m * -Real.exp (-t))) =
        Real.sign (p 0) * (uVal p t) ^ 2 -
          3 * (m * Real.exp (-t)) * Real.sign (Real.sign (p 0) * (uVal p t) ^ 2) *
            Real.sqrt |Real.sign (p 0) * (uVal p t) ^ 2|
      by_cases hvt : v t ≤ 0
      · have hu0 : uVal p t = 0 := max_eq_left hvt
        simp [hu0]
      · push Not at hvt
        have hu_eq : uVal p t = v t := max_eq_right hvt.le
        have hp0 : p 0 ≠ 0 := by
          intro hp0
          have := uVal_eq_zero_of_p0_zero hp0 ht
          linarith
        rw [hu_eq, sign_mul_pos_sq hvt, sqrt_abs_sign_mul_sq hp0 hvt.le]
        dsimp only [v]
        ring
    rw [hderiv_eq] at hscaled
    exact hscaled
  · have h3 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h
    have h := h3.const_mul (p 1)
    have hfn : (fun τ => p 1 * Real.exp (-τ)) = fun τ => flowVec p τ 1 := by
      ext τ; rfl
    rw [hfn] at h
    have hval : p 1 * -Real.exp (-t) = fVec (flowVec p t) 1 := by
      simp [fVec, flowVec]
    rw [hval] at h
    exact h

private lemma lyapunov_exists :
    ∃ V : OMA.S_mo_159109.State 2 → ℝ, ∀ x : OMA.S_mo_159109.State 2,
      ∃ dV : OMA.S_mo_159109.State 2 →L[ℝ] ℝ,
        HasFDerivAt V dV x ∧ (fVec x ≠ 0 → dV (fVec x) < 0) := by
  refine ⟨fun p => (p 1) ^ 2 + 100 * (p 1) ^ 4 - (p 0) ^ 2, fun p => ?_⟩
  let dV : OMA.S_mo_159109.State 2 →L[ℝ] ℝ :=
    (2 * p 1 + 400 * (p 1) ^ 3) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) -
    (2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  refine ⟨dV, ?_, ?_⟩
  · have hp0 : HasFDerivAt (fun q : OMA.S_mo_159109.State 2 => q 0)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 : HasFDerivAt (fun q : OMA.S_mo_159109.State 2 => q 1)
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt
    have h1 := ((hasDerivAt_pow 2 (p 1)).comp_hasFDerivAt p hp1)
    have h2 := ((hasDerivAt_pow 4 (p 1)).comp_hasFDerivAt p hp1).const_mul 100
    have h3 := ((hasDerivAt_pow 2 (p 0)).comp_hasFDerivAt p hp0)
    have h := (h1.add h2).sub h3
    have hdV :
        ((↑(2 : ℕ) * p 1 ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2) +
          (100 : ℝ) • ((↑(4 : ℕ) * p 1 ^ (4 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2))) -
          (↑(2 : ℕ) * p 0 ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2) = dV := by
      ext q
      simp [dV]
      ring
    rw [← hdV]
    exact h
  · intro hne
    have hpne : p ≠ 0 := by
      intro hp0
      apply hne
      subst hp0
      ext i
      fin_cases i <;> simp [fVec]
    have hpos : 0 < (p 0) ^ 2 + (p 1) ^ 2 := by
      by_contra hle
      push Not at hle
      apply hpne
      ext i
      fin_cases i
      · change p 0 = 0; nlinarith
      · change p 1 = 0; nlinarith
    have heval : dV (fVec p) =
        -2 * (p 1) ^ 2 - 400 * (p 1) ^ 4 - 2 * (p 0) ^ 2 +
          6 * max 0 (p 1) * (p 0 * Real.sign (p 0)) * Real.sqrt |p 0| := by
      simp [dV, fVec]
      ring
    rw [heval, mul_rsign_eq_abs]
    set r : ℝ := Real.sqrt |p 0|
    set m : ℝ := max 0 (p 1)
    have hr2 : r ^ 2 = |p 0| := Real.sq_sqrt (abs_nonneg _)
    have hr4 : r ^ 4 = (p 0) ^ 2 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = |p 0| ^ 2 := by rw [hr2]
        _ = (p 0) ^ 2 := sq_abs (p 0)
    have hm4 : m ^ 4 ≤ (p 1) ^ 4 := by
      by_cases h1 : 0 ≤ p 1
      · simp [m, max_eq_right h1]
      · push Not at h1
        simp only [m, max_eq_left h1.le, zero_pow (by norm_num : 4 ≠ 0)]
        positivity
    have h6 : 6 * m * (r ^ 2) * r ≤ (3 / 2) * r ^ 4 + (81 / 2) * m ^ 4 := by
      nlinarith [sq_nonneg (r ^ 2 - 3 * m * r), sq_nonneg (r ^ 2 - 9 * m ^ 2)]
    rw [← hr2]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg ((p 1) ^ 2)]

private lemma isUnstable_zero : OMA.S_mo_159109.IsUnstableEquilibrium fVec 0 := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [fVec]
  · let Dcoords : Fin 2 → (OMA.S_mo_159109.State 2 →L[ℝ] ℝ) :=
      ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2),
        -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2))]
    let D : OMA.S_mo_159109.State 2 →L[ℝ] OMA.S_mo_159109.State 2 :=
      ContinuousLinearMap.pi Dcoords
    refine ⟨D, 1, 0, ![1, 0], 0, ?_, by norm_num,
      Or.inl (fun h => by have := congrFun h 0; simp at this), ?_, ?_⟩
    · rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · have hproj : HasFDerivAt (fun q : OMA.S_mo_159109.State 2 => q 0)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) 0 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt
        have hrem : HasFDerivAt
            (fun q : OMA.S_mo_159109.State 2 =>
              3 * max 0 (q 1) * Real.sign (q 0) * Real.sqrt |q 0|)
            (0 : OMA.S_mo_159109.State 2 →L[ℝ] ℝ) 0 := by
          rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
          intro c hc
          have hδ : 0 < (c / 3) ^ 2 := by positivity
          filter_upwards [Metric.ball_mem_nhds (0 : OMA.S_mo_159109.State 2) hδ] with q hq
          rw [Metric.mem_ball, dist_zero_right] at hq
          simp only [Pi.zero_apply, max_self, mul_zero, zero_mul, sub_zero,
            zero_apply, Real.norm_eq_abs, abs_mul]
          have hq0 : |q 0| ≤ ‖q‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm q 0
          have hq1 : |q 1| ≤ ‖q‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm q 1
          have hm1 : |max (0 : ℝ) (q 1)| ≤ ‖q‖ := by
            by_cases h1 : 0 ≤ q 1
            · rw [max_eq_right h1, abs_of_nonneg h1]
              exact (le_abs_self (q 1)).trans hq1
            · push Not at h1
              rw [max_eq_left h1.le, abs_zero]
              exact norm_nonneg q
          have hsq : Real.sqrt |q 0| ≤ c / 3 := by
            calc Real.sqrt |q 0| ≤ Real.sqrt ((c / 3) ^ 2) :=
                  Real.sqrt_le_sqrt (hq0.trans hq.le)
              _ = c / 3 := Real.sqrt_sq (by linarith)
          have hsign : |Real.sign (q 0)| ≤ 1 := abs_sign_le_one (q 0)
          have hsq_nn : 0 ≤ Real.sqrt |q 0| := Real.sqrt_nonneg _
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hsq_nn]
          have h1 : 3 * |max (0 : ℝ) (q 1)| * |Real.sign (q 0)| ≤ 3 * ‖q‖ := by
            have := mul_le_mul_of_nonneg_left hsign
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (max (0 : ℝ) (q 1))))
            nlinarith
          calc 3 * |max (0 : ℝ) (q 1)| * |Real.sign (q 0)| * Real.sqrt |q 0|
              ≤ (3 * ‖q‖) * (c / 3) := mul_le_mul h1 hsq hsq_nn (by positivity)
            _ = c * ‖q‖ := by ring
        have hsub := hproj.sub hrem
        change HasFDerivAt (fun q : OMA.S_mo_159109.State 2 => fVec q 0) (Dcoords 0) 0
        have hD0 : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2) - 0 =
            Dcoords 0 := by
          ext q; simp [Dcoords]
        have hfn0 : (fun q : OMA.S_mo_159109.State 2 => q 0) -
            (fun q => 3 * max 0 (q 1) * Real.sign (q 0) * Real.sqrt |q 0|) =
            fun q => fVec q 0 := by
          ext q; rfl
        rwa [hfn0, hD0] at hsub
      · have hproj : HasFDerivAt (fun q : OMA.S_mo_159109.State 2 => -q 1)
            (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2))) 0 :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt).neg
        change HasFDerivAt (fun q : OMA.S_mo_159109.State 2 => fVec q 1) (Dcoords 1) 0
        have hD1 : -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)) =
            Dcoords 1 := by
          ext q; simp [Dcoords]
        have hfn1 : (fun q : OMA.S_mo_159109.State 2 => -q 1) = fun q => fVec q 1 := by
          ext q; rfl
        rwa [hfn1, hD1] at hproj
    · ext i; fin_cases i <;> simp [D, Dcoords]
    · ext i; fin_cases i <;> simp [D, Dcoords]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159109.main) := by
  intro hmain
  have hvol := hmain 2 fVec flowVec continuousOn_flowVec flowVec_zero flowVec_add
    hasDerivWithinAt_flowVec lyapunov_exists
  let B : Set (OMA.S_mo_159109.State 2) :=
    Set.univ.pi (fun i : Fin 2 => if i = 0 then Set.Ioo (0 : ℝ) 1 else Set.Ioo (1 : ℝ) 2)
  have hsub : B ⊆ {x : OMA.S_mo_159109.State 2 | ∃ p : OMA.S_mo_159109.State 2,
      OMA.S_mo_159109.IsUnstableEquilibrium fVec p ∧
      OMA.S_mo_159109.IsOmegaLimitPoint (flowVec x) p} := by
    intro q hq
    refine ⟨0, isUnstable_zero, ?_⟩
    intro T ε hε
    have hq0 : q 0 ∈ Set.Ioo (0 : ℝ) 1 := by simpa [B] using hq 0 (Set.mem_univ 0)
    have hq1 : q 1 ∈ Set.Ioo (1 : ℝ) 2 := by simpa [B] using hq 1 (Set.mem_univ 1)
    have hr_lt : Real.sqrt |q 0| < 1 := by
      rw [abs_of_pos hq0.1]
      calc Real.sqrt (q 0) < Real.sqrt 1 := Real.sqrt_lt_sqrt hq0.1.le hq0.2
        _ = 1 := Real.sqrt_one
    have hm : max 0 (q 1) = q 1 := max_eq_right (by linarith [hq1.1])
    have hmr : 0 < q 1 - Real.sqrt |q 0| := by linarith [hq1.1]
    let t0 : ℝ := max (max 0 T) (max (Real.log (2 / ε) + 1) (2 * Real.log (q 1 / (q 1 - Real.sqrt |q 0|)) + 1))
    refine ⟨t0, le_max_left _ _, ?_⟩
    have ht0_nn : 0 ≤ t0 := (le_max_left 0 T).trans (le_max_left _ _)
    have ht_eps : Real.log (2 / ε) < t0 := by
      have h1 : Real.log (2 / ε) + 1 ≤ t0 := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have ht_u : 2 * Real.log (q 1 / (q 1 - Real.sqrt |q 0|)) < t0 := by
      have h1 : 2 * Real.log (q 1 / (q 1 - Real.sqrt |q 0|)) + 1 ≤ t0 :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hu0 : uVal q t0 = 0 := by
      unfold uVal
      rw [hm]
      apply max_eq_left
      have hexp1 : q 1 / (q 1 - Real.sqrt |q 0|) < Real.exp (t0 / 2) := by
        rw [← Real.exp_log (div_pos (by linarith [hq1.1]) hmr)]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hmul : q 1 < (q 1 - Real.sqrt |q 0|) * Real.exp (t0 / 2) := by
        have := mul_lt_mul_of_pos_left hexp1 hmr
        rwa [mul_div_cancel₀ _ hmr.ne'] at this
      have hexp2 : Real.exp (-t0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [hq1.1]
    rw [dist_zero_right, pi_norm_lt_iff hε]
    intro i
    fin_cases i
    · change ‖flowVec q t0 0‖ < ε
      simp [flowVec, hu0, hε]
    · change ‖flowVec q t0 1‖ < ε
      simp only [flowVec, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs]
      rw [abs_of_pos (mul_pos (by linarith [hq1.1]) (Real.exp_pos (-t0)))]
      have h2 : 2 / ε < Real.exp t0 := by
        rw [← Real.exp_log (div_pos (by norm_num : (0 : ℝ) < 2) hε)]
        exact Real.exp_lt_exp.mpr ht_eps
      have h3 : 2 * Real.exp (-t0) < ε := by
        rw [Real.exp_neg]
        have := (div_lt_iff₀ hε).mp h2
        have hpos_e : 0 < Real.exp t0 := Real.exp_pos t0
        have := (div_lt_iff₀ hpos_e).mpr (by linarith : 2 < ε * Real.exp t0)
        simpa [div_eq_mul_inv] using this
      nlinarith [hq1.2, Real.exp_pos (-t0)]
  have hB0 : volume B = 0 := measure_mono_null hsub hvol
  have hB1 : volume B = 1 := by
    rw [show (volume : Measure (OMA.S_mo_159109.State 2)) =
        Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Ioo]
    norm_num
  rw [hB1] at hB0
  exact one_ne_zero hB0
