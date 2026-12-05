import OMAStatements.S_mo_202357
import Mathlib

open MeasureTheory Set Metric in
lemma OMA.param (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2)) (s : ℝ) :
    IntervalIntegrable (fun t => deriv (fun z => F z t) s) volume 0 1 ∧
    HasDerivAt (fun z => ∫ t in (0:ℝ)..1, F z t)
      (∫ t in (0:ℝ)..1, deriv (fun z => F z t) s) s := by
  have hdiff : ∀ z t, HasDerivAt (fun z => F z t)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (z, t) (1, 0)) z := by
    intro z t
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (z, t)) (z, t) :=
      (hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun z : ℝ => (z, t)) ((1 : ℝ), (0 : ℝ)) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z t)
    exact h1.comp_hasDerivAt z h2
  have hcont : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) p (1, 0)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hderiv : ∀ z t, deriv (fun z => F z t) z
      = fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (z, t) (1, 0) := fun z t => (hdiff z t).deriv
  have hFc : ∀ z, Continuous (F z) := fun z =>
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall s 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hcont.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := fun z t => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (z, t) (1, 0))
    (x₀ := s) (a := 0) (b := 1) (bound := fun _ => M) (s := ball s 1) (ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun z => (hFc z).aestronglyMeasurable)
    ((hFc s).intervalIntegrable 0 1)
    (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht z hz =>
      hM (z, t) ⟨ball_subset_closedBall hz, by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ z _ => hdiff z t)
  have e : (fun t => deriv (fun z => F z t) s)
      = fun t => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t) (1, 0) := funext fun t => hderiv s t
  rw [e]
  exact key

open OMA.S_mo_202357 in
lemma OMA.d1 (f : Coeff) (hf : Reg f) (r t : ℝ) : Differentiable ℝ (fun z => f z r t) :=
  (hf.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const (r, t)))

open OMA.S_mo_202357 in
lemma OMA.d2 (f : Coeff) (hf : Reg f) (s t : ℝ) : Differentiable ℝ (fun z => f s z t) :=
  (hf.differentiable one_ne_zero).comp
    ((differentiable_const s).prodMk (differentiable_id.prodMk (differentiable_const t)))

open OMA.S_mo_202357 in
lemma OMA.d3 (f : Coeff) (hf : Reg f) (s r : ℝ) : Differentiable ℝ (f s r) :=
  (hf.differentiable one_ne_zero).comp
    ((differentiable_const s).prodMk ((differentiable_const r).prodMk differentiable_id))

open OMA.S_mo_202357 in
theorem OMA.solution : type_of% @OMA.S_mo_202357.main := by
  intro A B C P Q hA hB hC hP hQ h1 h2 h3 s r
  have c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 r p.2 - Q p.1 r p.2) :=
    (hB.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).sub
      (hQ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
  have c2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => A s p.1 p.2 - P s p.1 p.2) :=
    (hA.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))).sub
      (hP.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))
  have L1 := OMA.param (fun z t => B z r t - Q z r t) c1 s
  have L2 := OMA.param (fun z t => A s z t - P s z t) c2 r
  have hpt : ∀ t, deriv (fun z => B z r t - Q z r t) s - deriv (fun z => A s z t - P s z t) r
      = deriv (C s r) t := by
    intro t
    have e1 : deriv (fun z => B z r t - Q z r t) s = ds B s r t - ds Q s r t :=
      (HasDerivAt.sub (OMA.d1 B hB r t s).hasDerivAt (OMA.d1 Q hQ r t s).hasDerivAt).deriv
    have e2 : deriv (fun z => A s z t - P s z t) r = dr A s r t - dr P s r t :=
      (HasDerivAt.sub (OMA.d2 A hA s t r).hasDerivAt (OMA.d2 P hP s t r).hasDerivAt).deriv
    have e3 := h1 s r t
    have e4 := h2 s r t
    have e5 : dt C s r t = deriv (C s r) t := rfl
    rw [e1, e2, ← e5]
    linarith
  rw [L1.2.deriv, L2.2.deriv, ← intervalIntegral.integral_sub L1.1 L2.1]
  have hint : IntervalIntegrable (deriv (C s r)) MeasureTheory.volume 0 1 := by
    have h := L1.1.sub L2.1
    have e : (fun t => deriv (fun z => B z r t - Q z r t) s - deriv (fun z => A s z t - P s z t) r)
        = deriv (C s r) := funext hpt
    rwa [e] at h
  have e6 : (∫ t in (0:ℝ)..1, (deriv (fun z => B z r t - Q z r t) s - deriv (fun z => A s z t - P s z t) r))
      = ∫ t in (0:ℝ)..1, deriv (C s r) t := by
    refine intervalIntegral.integral_congr fun t _ => hpt t
  rw [e6, intervalIntegral.integral_deriv_eq_sub (fun t _ => OMA.d3 C hC s r t) hint, h3, sub_self]
