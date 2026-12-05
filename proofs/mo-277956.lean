import OMAStatements.S_mo_277956
import Mathlib

open MeasureTheory Set Filter Topology

namespace OMA.S_mo_277956

lemma g_integrableOn {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi x) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) / x) (Ioi x) :=
    (integrableOn_exp_neg_Ioi x).div_const x
  refine Integrable.mono' h1 ?_ ?_
  · exact (by fun_prop : Measurable (fun t : ℝ => Real.exp (-t) / t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : x < t := ht
    have ht0 : 0 < t := hx.trans ht'
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) ht0)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hx ht'.le

lemma E1_eq {x : ℝ} (hx : 0 < x) :
    E1 x = (∫ t in x..1, Real.exp (-t) / t) + E1 1 := by
  unfold E1
  exact (intervalIntegral.integral_interval_add_Ioi (g_integrableOn hx)
    (g_integrableOn one_pos)).symm

lemma g_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t : ℝ => Real.exp (-t) / t) x := by
  have h : ContinuousAt (fun t : ℝ => Real.exp (-t)) x := by fun_prop
  exact h.div continuousAt_id hx.ne'

lemma E1_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt E1 (-(Real.exp (-x) / x)) x := by
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume x 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (lt_min hx one_pos) ht.1
    exact (g_continuousAt ht0).continuousWithinAt
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => Real.exp (-t) / t) (𝓝 x) :=
    (by fun_prop : Measurable (fun t : ℝ => Real.exp (-t) / t)).stronglyMeasurable.stronglyMeasurableAtFilter
  have h := (intervalIntegral.integral_hasDerivAt_left hint hmeas (g_continuousAt hx)).add_const
    (E1 1)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with u hu
  exact E1_eq hu

/-- The difference `E₁(x) - e^{-x}`. -/
noncomputable def D (x : ℝ) : ℝ := E1 x - Real.exp (-x)

/-- The function `x E₁(x)`. -/
noncomputable def F (x : ℝ) : ℝ := x * E1 x

lemma D_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt D (Real.exp (-x) - Real.exp (-x) / x) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    have := (hasDerivAt_neg x).exp
    simpa using this
  have h := (E1_hasDerivAt hx).sub h1
  have e : -(Real.exp (-x) / x) - -Real.exp (-x) = Real.exp (-x) - Real.exp (-x) / x := by ring
  rw [e] at h
  exact h

lemma F_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt F (D x) x := by
  have h := (hasDerivAt_id x).mul (E1_hasDerivAt hx)
  have e : 1 * E1 x + id x * -(Real.exp (-x) / x) = D x := by
    unfold D
    simp only [id]
    field_simp
    ring
  rw [e] at h
  exact h

lemma D_nonpos {x : ℝ} (hx : 1 ≤ x) : D x ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have h := setIntegral_mono_on (g_integrableOn hx0) (integrableOn_exp_neg_Ioi x)
    measurableSet_Ioi (fun t ht => by
      have ht' : x < t := ht
      exact div_le_self (Real.exp_pos _).le (by linarith))
  rw [integral_exp_neg_Ioi] at h
  unfold D E1
  linarith

lemma D_strictMonoOn : StrictMonoOn D (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
    exact (D_hasDerivAt hx0).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [(D_hasDerivAt hx0).deriv, sub_pos]
    exact div_lt_self (Real.exp_pos _) hx1

lemma D_strictAntiOn : StrictAntiOn D (Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
  · intro x hx
    exact (D_hasDerivAt hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(D_hasDerivAt hx.1).deriv, sub_neg]
    rw [lt_div_iff₀ hx.1]
    have := Real.exp_pos (-x)
    nlinarith [hx.2]

lemma D_neg {x : ℝ} (hx : 1 ≤ x) : D x < 0 := by
  have h1 : D x < D (x + 1) :=
    D_strictMonoOn hx (show (1 : ℝ) ≤ x + 1 by linarith) (by linarith)
  have h2 : D (x + 1) ≤ 0 := D_nonpos (by linarith)
  linarith

lemma zero_lt_one' {x : ℝ} (hx : 0 < x) (h : E1 x = Real.exp (-x)) : x ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨hx, ?_⟩
  by_contra hcon
  have h1 : D x < 0 := D_neg (le_of_lt (not_le.mp hcon))
  unfold D at h1
  linarith

lemma F_le {x₀ : ℝ} (hx₀ : 0 < x₀) (h : E1 x₀ = Real.exp (-x₀)) {x : ℝ} (hx : 0 < x) :
    F x ≤ F x₀ := by
  have hmem := zero_lt_one' hx₀ h
  have hD0 : D x₀ = 0 := by unfold D; linarith
  rcases le_total x x₀ with hle | hle
  · have hmono : MonotoneOn F (Ioc 0 x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 x₀)
      · intro y hy
        exact (F_hasDerivAt hy.1).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        exact (F_hasDerivAt hy.1).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        rw [(F_hasDerivAt hy.1).deriv]
        have : D x₀ < D y :=
          D_strictAntiOn ⟨hy.1, hy.2.le.trans hmem.2⟩ hmem hy.2
        linarith
    exact hmono ⟨hx, hle⟩ ⟨hx₀, le_rfl⟩ hle
  · have hanti : AntitoneOn F (Ici x₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici x₀)
      · intro y hy
        have hy0 : 0 < y := lt_of_lt_of_le hx₀ hy
        exact (F_hasDerivAt hy0).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hy0 : 0 < y := hx₀.trans hy
        exact (F_hasDerivAt hy0).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hy' : x₀ < y := hy
        have hy0 : 0 < y := hx₀.trans hy'
        rw [(F_hasDerivAt hy0).deriv]
        rcases le_total y 1 with hy1 | hy1
        · have : D y < D x₀ := D_strictAntiOn hmem ⟨hy0, hy1⟩ hy'
          linarith
        · exact (D_neg hy1).le
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hle) hle

end OMA.S_mo_277956

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  refine ⟨?_, ?_⟩
  · intro x₀ hx₀ h x hx
    exact OMA.S_mo_277956.F_le hx₀ h hx
  · intro x₀ x₁ hx₀ hx₁ h₀ h₁
    have m₀ := OMA.S_mo_277956.zero_lt_one' hx₀ h₀
    have m₁ := OMA.S_mo_277956.zero_lt_one' hx₁ h₁
    apply OMA.S_mo_277956.D_strictAntiOn.injOn m₀ m₁
    unfold OMA.S_mo_277956.D
    rw [h₀, h₁]
    simp
