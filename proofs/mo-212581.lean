import OMAStatements.S_mo_212581
import Mathlib

namespace OMA.Aux212581

open MeasureTheory Set

/-- coefficients of the operator `P u = x * u'`: `c 0 = 0`, `c 1 = id`. -/
def cf : Fin (1 + 1) → ℝ → ℝ := fun k t => if k = 0 then 0 else t

lemma cf_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (cf k) := by
  intro k
  unfold cf
  split_ifs
  · exact contDiff_const
  · exact contDiff_id

lemma integrand_eq (φ : ℝ → ℝ) (x : ℝ) :
    ∑ k : Fin (1 + 1), (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => cf k t * φ t) x
      = - deriv (fun t => t * φ t) x := by
  simp [Fin.sum_univ_two, cf, iteratedDeriv_one]

lemma one_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

lemma top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
  simp

lemma H_ker (H : ℝ → ℝ) (hH : ∀ x, H x = if 0 < x then 1 else 0) :
    OMA.S_mo_212581.InDistKer (-1) 1 (m := 1) cf H := by
  have hHf : H = fun x => if 0 < x then 1 else 0 := funext hH
  refine ⟨?_, ?_⟩
  · refine MemLp.of_bound ?_ 1 ?_
    · rw [hHf]
      exact (Measurable.ite measurableSet_Ioi measurable_const
        measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [hH]
      split_ifs <;> simp
  · intro φ hφ hc hsupp
    simp_rw [integrand_eq]
    have hg : ∀ x, HasDerivAt (fun t => t * φ t) (deriv (fun t => t * φ t) x) x := fun x =>
      (differentiableAt_id.mul (hφ.differentiable top_ne_zero x)).hasDerivAt
    have h1 : φ 1 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact lt_irrefl _ (hsupp h).2
    have hcont : Continuous (deriv (fun t : ℝ => t * φ t)) :=
      (contDiff_id.mul hφ).continuous_deriv one_le_top
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hind : ∀ x, H x * -deriv (fun t => t * φ t) x
        = (Ioi (0:ℝ)).indicator (fun x => -deriv (fun t => t * φ t) x) x := by
      intro x
      rw [hH]
      by_cases hx : 0 < x <;> simp [hx]
    simp_rw [hind]
    rw [setIntegral_indicator measurableSet_Ioi]
    have hset : Ioc (-1:ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · intro h
        exact ⟨h.2, h.1.2⟩
      · intro h
        exact ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
    rw [hset, ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
        (hcont.intervalIntegrable _ _)]
    simp [h1]

lemma const_of_ker (v : ℝ → ℝ) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Icc (-1) 1))
    (hker : OMA.S_mo_212581.InDistKer (-1) 1 (m := 1) cf v) :
    ∀ x ∈ Icc (-1:ℝ) 1, v x = v (-1) := by
  obtain ⟨-, hker⟩ := hker
  simp_rw [integrand_eq] at hker
  have hv'cont : ContinuousOn (derivWithin v (Icc (-1:ℝ) 1)) (Icc (-1:ℝ) 1) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) one_le_top
  have hvcont : ContinuousOn v (Icc (-1:ℝ) 1) := hv.continuousOn
  have hvdiff : DifferentiableOn ℝ v (Icc (-1:ℝ) 1) := hv.differentiableOn top_ne_zero
  have hvd : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt v (derivWithin v (Icc (-1:ℝ) 1) x) x := by
    intro x hx
    exact (hvdiff x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  -- the function `x * v' x` is orthogonal to all test functions
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioo (-1:ℝ) 1 →
      ∫ x, g x • (derivWithin v (Icc (-1:ℝ) 1) x * x) = 0 := by
    intro g hg hgc hgs
    have hg1 : g 1 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact lt_irrefl _ (hgs h).2
    have hgm1 : g (-1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact lt_irrefl _ (hgs h).1
    have hzero : ∀ x, x ∉ Ioc (-1:ℝ) 1 → g x • (derivWithin v (Icc (-1:ℝ) 1) x * x) = 0 := by
      intro x hx
      have : g x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        exact hx (Ioo_subset_Ioc_self (hgs h))
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hG : ∀ x, HasDerivAt (fun t => t * g t) (deriv (fun t => t * g t) x) x := fun x =>
      (differentiableAt_id.mul (hg.differentiable top_ne_zero x)).hasDerivAt
    have hGcont : Continuous (deriv (fun t : ℝ => t * g t)) :=
      (contDiff_id.mul hg).continuous_deriv one_le_top
    have hGc : Continuous (fun t : ℝ => t * g t) := continuous_id.mul hg.continuous
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (-1:ℝ)) (b := 1) (u := v) (v := fun t => t * g t)
      (u' := derivWithin v (Icc (-1:ℝ) 1)) (v' := deriv (fun t => t * g t))
      (by rw [uIcc_of_le (by norm_num)]; exact hvcont) hGc.continuousOn
      (by
        intro x hx
        rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
        exact hvd x hx)
      (fun x _ => hG x)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (by norm_num)]; exact hv'cont)
      (hGcont.intervalIntegrable _ _)
    have h0 := hker g hg hgc hgs
    simp only [mul_neg, intervalIntegral.integral_neg, neg_eq_zero] at h0
    rw [h0] at hparts
    simp only [hg1, hgm1, mul_zero, sub_zero, zero_sub] at hparts
    have : ∫ x in (-1:ℝ)..1, g x • (derivWithin v (Icc (-1:ℝ) 1) x * x)
        = ∫ x in (-1:ℝ)..1, derivWithin v (Icc (-1:ℝ) 1) x * (x * g x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [smul_eq_mul]
      ring
    rw [this]
    linarith
  have hloc : LocallyIntegrableOn (fun x => derivWithin v (Icc (-1:ℝ) 1) x * x) (Ioo (-1:ℝ) 1) :=
    ((hv'cont.mono Ioo_subset_Icc_self).mul continuousOn_id).locallyIntegrableOn measurableSet_Ioo
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key
  have hae2 : derivWithin v (Icc (-1:ℝ) 1) =ᵐ[volume.restrict (Icc (-1:ℝ) 1)] 0 := by
    have hne : ∀ c : ℝ, ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
      intro c
      rw [ae_iff]
      simp
    have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae (hne 0), ae_restrict_of_ae (hne 1),
      ae_restrict_of_ae (hne (-1)), hmem] with x hx h0 h1 hm1 hxm
    have hxo : x ∈ Ioo (-1:ℝ) 1 :=
      ⟨lt_of_le_of_ne hxm.1 (Ne.symm hm1), lt_of_le_of_ne hxm.2 h1⟩
    have := hx hxo
    simpa [h0] using this
  have hzero := Measure.eqOn_Icc_of_ae_eq (μ := (volume : Measure ℝ)) (a := (-1:ℝ)) (b := 1)
    (by norm_num) hae2 hv'cont continuousOn_const
  exact constant_of_derivWithin_zero hvdiff (fun x hx => hzero (Ico_subset_Icc_self hx))

lemma integral_H (H : ℝ → ℝ) (hH : ∀ x, H x = if 0 < x then 1 else 0) (c : ℝ) :
    ∫ x in (-1:ℝ)..1, (H x - c) ^ 2 = c ^ 2 + (1 - c) ^ 2 := by
  have e1 : EqOn (fun _ : ℝ => c ^ 2) (fun x => (H x - c) ^ 2) (Ioc (-1:ℝ) 0) := by
    intro x hx
    have : ¬ (0 < x) := not_lt.mpr hx.2
    simp [hH, this]
  have e2 : EqOn (fun _ : ℝ => (1 - c) ^ 2) (fun x => (H x - c) ^ 2) (Ioc (0:ℝ) 1) := by
    intro x hx
    simp [hH, hx.1]
  have h1 : ∫ x in (-1:ℝ)..0, (H x - c) ^ 2 = c ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_congr_fun measurableSet_Ioc e1]
    simp
  have h2 : ∫ x in (0:ℝ)..1, (H x - c) ^ 2 = (1 - c) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_congr_fun measurableSet_Ioc e2]
    simp
  have i1 : IntervalIntegrable (fun x => (H x - c) ^ 2) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (integrableOn_const (by simp)).congr_fun e1 measurableSet_Ioc
  have i2 : IntervalIntegrable (fun x => (H x - c) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (integrableOn_const (by simp)).congr_fun e2 measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, h1, h2]

end OMA.Aux212581

theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro h
  obtain ⟨v, hv, hker, hlt⟩ := h (-1) 1 (by norm_num) 1 OMA.Aux212581.cf
    OMA.Aux212581.cf_smooth (fun x => if 0 < x then 1 else 0)
    (OMA.Aux212581.H_ker _ (fun _ => rfl)) (1 / 2) (by norm_num)
  have hconst := OMA.Aux212581.const_of_ker v hv hker
  have hint : ∫ x in (-1:ℝ)..1, ((fun x : ℝ => if 0 < x then (1:ℝ) else 0) x - v x) ^ 2
      = ∫ x in (-1:ℝ)..1, ((fun x : ℝ => if 0 < x then (1:ℝ) else 0) x - v (-1)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [hconst x hx]
  rw [hint, OMA.Aux212581.integral_H _ (fun _ => rfl)] at hlt
  nlinarith [sq_nonneg (2 * v (-1) - 1)]
