import OMAStatements.S_mo_419894
import Mathlib

open Set MeasureTheory
open scoped BigOperators

namespace OMA

open OMA.S_mo_419894

lemma radCont : Continuous radius := by
  unfold radius
  fun_prop

lemma lowerW {x y : ℝ} (hx : 0 < x) (hy : y ∈ Icc 0 x) :
    (8 * x ^ 2)⁻¹ ≤ kernel (x,y) ∧ x ≤ radius (x,y) := by
  have h0 : 0 ≤ radius (x,y) := Real.sqrt_nonneg _
  have hs : radius (x,y) ^ 2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have hu : radius (x,y) ≤ 2*x := by nlinarith [mul_self_le_mul_self hy.1 hy.2]
  have hl : x ≤ radius (x,y) := by nlinarith [sq_nonneg y]
  refine ⟨?_, hl⟩
  change (8*x^2)⁻¹ ≤ x / radius (x,y)^3
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (pow_pos (hx.trans_le hl) 3)]
  nlinarith [pow_le_pow_left₀ h0 hu 3]

lemma compactA (e R : ℝ) : IsCompact {z | e ≤ radius z ∧ radius z ≤ R} := by
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R) R ×ˢ Icc (-R) R)).of_isClosed_subset
  · exact (isClosed_le continuous_const radCont).inter (isClosed_le radCont continuous_const)
  · intro z hz
    have hr := hz.2
    have hs : radius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
    have h0 : 0 ≤ radius z := Real.sqrt_nonneg _
    change (-R ≤ z.1 ∧ z.1 ≤ R) ∧ (-R ≤ z.2 ∧ z.2 ≤ R)
    have h1 : |z.1| ≤ radius z := by nlinarith [sq_abs z.1, sq_nonneg z.2, abs_nonneg z.1]
    have h2 : |z.2| ≤ radius z := by nlinarith [sq_abs z.2, sq_nonneg z.1, abs_nonneg z.2]
    exact ⟨abs_le.mp (h1.trans hr), abs_le.mp (h2.trans hr)⟩

lemma goodA (e R : ℝ) (he : 0 < e) : IntegrableOn kernel {z | e ≤ radius z ∧ radius z ≤ R} := by
  apply ContinuousOn.integrableOn_compact (compactA e R)
  apply continuous_fst.continuousOn.div ((radCont.pow 3).continuousOn)
  intro z hz
  exact pow_ne_zero _ (ne_of_gt (he.trans_le hz.1))

lemma zeroA (e R : ℝ) : ∫ z in {z | e ≤ radius z ∧ radius z ≤ R}, kernel z = 0 := by
  classical
  let A := {z | e ≤ radius z ∧ radius z ≤ R}
  have hm : MeasurableSet A := (compactA e R).isClosed.measurableSet
  change (∫ z in A, kernel z) = 0
  rw [← integral_indicator hm]
  have hh := integral_neg_eq_self (A.indicator kernel) volume
  have hr (z : ℝ × ℝ) : radius (-z) = radius z := by simp [radius]
  have hk (z : ℝ × ℝ) : kernel (-z) = -kernel z := by simp [kernel, hr, neg_div]
  have hg : (fun z => A.indicator kernel (-z)) = fun z => - A.indicator kernel z := by
    funext z
    by_cases h : z ∈ A
    · have h' : -z ∈ A := by simpa [A, hr] using h
      simp [indicator_of_mem h, indicator_of_mem h', hk]
    · have h' : -z ∉ A := by simpa [A, hr] using h
      simp [indicator_of_notMem h, indicator_of_notMem h']
  rw [hg, integral_neg] at hh
  linarith

lemma badE (e : ℝ) (he : 0 < e) : ¬ IntegrableOn kernel {z | e ≤ radius z} := by
  classical
  intro h
  let S := {z | e ≤ radius z}
  let W := {z : ℝ × ℝ | e < z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1}
  let g := W.indicator (fun z : ℝ × ℝ => (8*z.1^2)⁻¹)
  have hm : MeasurableSet S := measurableSet_Ici.preimage radCont.measurable
  have hw : MeasurableSet W := (isOpen_lt continuous_const continuous_fst).measurableSet.inter ((isClosed_le continuous_const continuous_snd).measurableSet.inter (isClosed_le continuous_snd continuous_fst).measurableSet)
  have hi : Integrable (S.indicator kernel) := (integrable_indicator_iff hm).mpr h
  have hg : Integrable g := by
    apply hi.mono
    · exact (Measurable.indicator (by fun_prop : Measurable (fun z : ℝ × ℝ => (8*z.1^2)⁻¹)) hw).aestronglyMeasurable
    · filter_upwards with z
      by_cases hz : z ∈ W
      · have ⟨h1,h2,h3⟩ := hz
        have ⟨ha,hb⟩ := lowerW (he.trans h1) ⟨h2,h3⟩
        have hz' : z ∈ S := le_trans h1.le hb
        simp only [g, indicator_of_mem hz, indicator_of_mem hz', Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity : 0 ≤ (8*z.1^2)⁻¹)]
        exact ha.trans (le_abs_self _)
      · simp [g, indicator_of_notMem hz]
  have hf := hg.integral_prod_left
  apply not_integrableOn_Ioi_inv (a := e)
  apply (hf.const_mul (8 : ℝ)).integrableOn.congr_fun _ measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := he.trans hx
  have hfun : (fun y => g (x,y)) = (Icc 0 x).indicator (fun _ : ℝ => (8*x^2)⁻¹) := by
    funext y
    by_cases hy : y ∈ Icc 0 x
    · have hz : (x,y) ∈ W := ⟨hx,hy.1,hy.2⟩
      simp [g, indicator_of_mem hz, indicator_of_mem hy]
    · have hz : (x,y) ∉ W := fun h => hy h.2
      simp [g, indicator_of_notMem hz, indicator_of_notMem hy]
  change 8 * (∫ y, g (x,y)) = x⁻¹
  rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const]
  simp [hx0.le]
  field_simp [ne_of_gt hx0]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_419894.main := by
  intro e he
  exact ⟨fun R => ⟨OMA.goodA e R he, OMA.zeroA e R⟩, OMA.badE e he⟩
