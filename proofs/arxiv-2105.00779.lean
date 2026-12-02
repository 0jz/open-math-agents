import OMAStatements.S_arxiv_2105_00779

/-!
# Proof of `arxiv-2105.00779` (Global representation of the fractional logistic solution)

Proves `OMA.S_arxiv_2105_00779.main` for all `α ∈ (0, 1)` and `c ∈ (0, 1)` via:
1. **Bielecki-norm Picard contraction:** With exponential weight `λ = 2 ^ (1 / α)`, the
   Riemann–Liouville kernel satisfies `∫ r in Ioi 0, exp(-(λ * r)) * kernel α r = λ ^ (-α) = 1 / 2`,
   and `clippedLogistic` is `1`-Lipschitz and bounded by `1 / 4`. Thus the Picard operator
   `quadrature α c` contracts by `1 / 2` in the `e^{λ t}`-weighted supremum norm, giving
   `|terms α c n t| ≤ (1 / 2) ^ (n + 1) * exp(λ * t)`.
2. **Convergence, error bound, continuity, fixed point, uniqueness:** The geometric series
   bound yields absolute convergence of `∑' n, terms α c n t`, the exact tail bound
   `‖globalFormula α c t - (quadrature α c)^[n] (fun _ => c) t‖ ≤ exp(λ * t) * (1 / 2) ^ n`,
   locally uniform continuity on `[0, ∞)`, the fixed-point identity `u = quadrature α c u`, and
   uniqueness of every `IsLogisticSolution`.
3. **Invariant box `[0, 1]`:** Nonnegativity of `clippedLogistic` gives `u t ≥ c > 0`. If
   `u t > 1`, letting `t₀ = sSup {s ∈ Icc 0 t | u s ≤ 1}` gives `u t₀ ≤ 1` and
   `clippedLogistic (u s) = 0` on `(t₀, t)`, so monotonicity of `(·)^(α - 1)` yields
   `u t ≤ u t₀ ≤ 1`, contradiction. Thus `clippedLogistic ∘ u = logistic ∘ u`.
4. **Caputo Laplace identity:** Tonelli's theorem (`lintegral_lintegral_swap`) on the
   nonnegative convolution integral yields `laplace p u - c / p = p ^ (-α) * laplace p (logistic ∘ u)`
   for every `p > 0`.
-/

namespace OMA.P_arxiv_2105_00779

open Filter MeasureTheory Set
open scoped Topology ENNReal
open OMA.S_arxiv_2105_00779

/-! ### 1. Properties of `logistic` and `clippedLogistic` -/

private lemma clamp_mem (x : ℝ) : max (0 : ℝ) (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp_lip (x y : ℝ) :
    |max (0 : ℝ) (min 1 x) - max (0 : ℝ) (min 1 y)| ≤ |x - y| := by
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma clippedLogistic_nonneg (x : ℝ) : 0 ≤ clippedLogistic x := by
  unfold clippedLogistic logistic
  have h := clamp_mem x
  nlinarith [h.1, h.2]

private lemma clippedLogistic_le_quarter (x : ℝ) : clippedLogistic x ≤ 1 / 4 := by
  unfold clippedLogistic logistic
  have h := clamp_mem x
  nlinarith [sq_nonneg (max (0 : ℝ) (min 1 x) - 1 / 2)]

private lemma clippedLogistic_lip (x y : ℝ) :
    |clippedLogistic x - clippedLogistic y| ≤ |x - y| := by
  unfold clippedLogistic logistic
  set u := max (0 : ℝ) (min 1 x)
  set v := max (0 : ℝ) (min 1 y)
  have hu := clamp_mem x
  have hv := clamp_mem y
  have hfac : u * (1 - u) - v * (1 - v) = (u - v) * (1 - u - v) := by ring
  rw [hfac, abs_mul]
  have h1 : |1 - u - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  calc |u - v| * |1 - u - v| ≤ |u - v| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |u - v| := mul_one _
    _ ≤ |x - y| := clamp_lip x y

private lemma clippedLogistic_eq_logistic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    clippedLogistic x = logistic x := by
  unfold clippedLogistic
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma clippedLogistic_of_ge_one {x : ℝ} (hx : 1 ≤ x) : clippedLogistic x = 0 := by
  unfold clippedLogistic logistic
  rw [min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  ring

private lemma clippedLogistic_continuous : Continuous clippedLogistic := by
  unfold clippedLogistic logistic
  have hc : Continuous (fun x : ℝ => max (0 : ℝ) (min 1 x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact hc.mul (continuous_const.sub hc)

/-! ### 2. Kernel and Gamma/Laplace integral lemmas -/

private lemma kernel_nonneg {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) : 0 ≤ kernel α r := by
  unfold kernel
  exact div_nonneg (Real.rpow_nonneg hr _) (Real.Gamma_pos_of_pos hα).le

private lemma kernel_aestronglyMeasurable (α : ℝ) :
    AEStronglyMeasurable (kernel α) (volume.restrict (Ioi (0 : ℝ))) := by
  unfold kernel
  exact (measurable_id.pow_const (α - 1)).div_const _ |>.aestronglyMeasurable

private lemma integrableOn_exp_neg_mul_kernel {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    IntegrableOn (fun r : ℝ => Real.exp (-(p * r)) * kernel α r) (Ioi 0) := by
  have hG : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (α - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hα
  have hcomp : IntegrableOn (fun r : ℝ => Real.exp (-(p * r)) * (p * r) ^ (α - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x ^ (α - 1)) 0 hp).mpr (by simpa using hG)
  have hscale : IntegrableOn (fun r : ℝ =>
      Real.exp (-(p * r)) * (p * r) ^ (α - 1) * (p ^ (1 - α) / Real.Gamma α)) (Ioi 0) :=
    hcomp.mul_const (p ^ (1 - α) / Real.Gamma α)
  refine hscale.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hrpos : 0 < r := hr
  dsimp only
  unfold kernel
  rw [Real.mul_rpow hp.le hrpos.le]
  have hp_pow : p ^ (α - 1) * p ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hp]; norm_num
  calc Real.exp (-(p * r)) * (p ^ (α - 1) * r ^ (α - 1)) * (p ^ (1 - α) / Real.Gamma α)
      = Real.exp (-(p * r)) * (r ^ (α - 1) / Real.Gamma α) * (p ^ (α - 1) * p ^ (1 - α)) := by ring
    _ = Real.exp (-(p * r)) * (r ^ (α - 1) / Real.Gamma α) := by rw [hp_pow, mul_one]

private lemma integral_exp_neg_mul_kernel {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(p * r)) * kernel α r = p ^ (-α) := by
  have hG : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (α - 1) = Real.Gamma α :=
    (Real.Gamma_eq_integral hα).symm
  have hcomp : ∫ r in Ioi (0 : ℝ), Real.exp (-(p * r)) * (p * r) ^ (α - 1) = p⁻¹ * Real.Gamma α := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ => Real.exp (-x) * x ^ (α - 1)) 0 hp
    simp only [mul_zero, smul_eq_mul, hG] at h1
    exact h1
  have hfactor : ∀ r ∈ Ioi (0 : ℝ),
      Real.exp (-(p * r)) * kernel α r =
        (p ^ (1 - α) / Real.Gamma α) * (Real.exp (-(p * r)) * (p * r) ^ (α - 1)) := by
    intro r hr
    have hrpos : 0 < r := hr
    unfold kernel
    rw [Real.mul_rpow hp.le hrpos.le]
    have hp_pow : p ^ (1 - α) * p ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hp]; norm_num
    calc Real.exp (-(p * r)) * (r ^ (α - 1) / Real.Gamma α)
        = (p ^ (1 - α) * p ^ (α - 1)) * (Real.exp (-(p * r)) * (r ^ (α - 1) / Real.Gamma α)) := by
            rw [hp_pow, one_mul]
      _ = (p ^ (1 - α) / Real.Gamma α) * (Real.exp (-(p * r)) * (p ^ (α - 1) * r ^ (α - 1))) := by
            ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfactor, integral_const_mul, hcomp]
  have hGne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hp_inv : p ^ (1 - α) * p⁻¹ = p ^ (-α) := by
    rw [← Real.rpow_neg_one p, ← Real.rpow_add hp]
    congr 1; ring
  calc p ^ (1 - α) / Real.Gamma α * (p⁻¹ * Real.Gamma α)
      = (p ^ (1 - α) * p⁻¹) * (Real.Gamma α / Real.Gamma α) := by ring
    _ = p ^ (-α) := by rw [hp_inv, div_self hGne, mul_one]

private lemma integrableOn_kernel_Ioo {α t : ℝ} (hα : 0 < α) :
    IntegrableOn (kernel α) (Ioo 0 t) := by
  by_cases ht : t ≤ 0
  · rw [Ioo_eq_empty (by linarith)]; exact integrableOn_empty
  have htpos : 0 < t := lt_of_not_ge ht
  have hdom : IntegrableOn (fun r : ℝ => Real.exp t * (Real.exp (-(1 * r)) * kernel α r)) (Ioo 0 t) :=
    ((integrableOn_exp_neg_mul_kernel hα zero_lt_one).mono_set Ioo_subset_Ioi_self).const_mul _
  refine hdom.mono' ((kernel_aestronglyMeasurable α).mono_measure
    (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hα hr.1.le)]
  have hexp : 1 ≤ Real.exp t * Real.exp (-(1 * r)) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hr.2])
  calc kernel α r = 1 * kernel α r := (one_mul _).symm
    _ ≤ (Real.exp t * Real.exp (-(1 * r))) * kernel α r :=
        mul_le_mul_of_nonneg_right hexp (kernel_nonneg hα hr.1.le)
    _ = Real.exp t * (Real.exp (-(1 * r)) * kernel α r) := by ring

private lemma integral_exp_neg_mul_kernel_Ioo_le {α p t : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ∫ r in Ioo 0 t, Real.exp (-(p * r)) * kernel α r ≤ p ^ (-α) := by
  rw [← integral_exp_neg_mul_kernel hα hp]
  refine setIntegral_mono_set (integrableOn_exp_neg_mul_kernel hα hp) ?_
    (Eventually.of_forall fun _ hx => Ioo_subset_Ioi_self hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (Real.exp_pos _).le (kernel_nonneg hα hr.le)

private lemma integral_comp_mul_Ioo {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, g (t * u) = t⁻¹ * ∫ r in Ioo 0 t, g r := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have hscale := Measure.integral_comp_mul_left (fun r => (Ioo 0 t).indicator g r) t
  simp only [abs_of_pos (inv_pos.mpr ht), smul_eq_mul] at hscale
  rw [← hscale]
  congr 1; funext u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · have htu : t * u ∈ Ioo 0 t := ⟨mul_pos ht hu.1, by nlinarith [hu.2]⟩
    simp [Set.indicator_of_mem hu, Set.indicator_of_mem htu]
  · have htu : t * u ∉ Ioo 0 t := by
      intro hmem
      apply hu
      exact ⟨pos_of_mul_pos_right hmem.1 ht.le, by nlinarith [hmem.2]⟩
    simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem htu]

private lemma integral_comp_sub_Ioo (t : ℝ) (g : ℝ → ℝ) :
    ∫ r in Ioo 0 t, g (t - r) = ∫ s in Ioo 0 t, g s := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have hsub := MeasureTheory.integral_sub_left_eq_self (fun s => (Ioo 0 t).indicator g s) volume t
  rw [← hsub]
  congr 1; funext r
  by_cases hr : r ∈ Ioo 0 t
  · have htr : t - r ∈ Ioo 0 t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp [Set.indicator_of_mem hr, Set.indicator_of_mem htr]
  · have htr : t - r ∉ Ioo 0 t := by
      intro hmem
      exact hr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem htr]

private lemma fractionalIntegral_eq_scaled {α t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    fractionalIntegral α g t =
      t ^ α * ∫ u in Ioo (0 : ℝ) 1, kernel α u * g (t * (1 - u)) := by
  unfold fractionalIntegral
  have hcomp := integral_comp_mul_Ioo ht (fun r => kernel α r * g (t - r))
  have hmul : ∫ r in Ioo 0 t, kernel α r * g (t - r) =
      t * ∫ u in Ioo (0 : ℝ) 1, kernel α (t * u) * g (t - t * u) := by
    rw [hcomp, mul_inv_cancel_left₀ ht.ne']
  rw [hmul]
  have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1,
      kernel α (t * u) * g (t - t * u) = t ^ (α - 1) * (kernel α u * g (t * (1 - u))) := by
    intro u hu
    unfold kernel
    rw [Real.mul_rpow ht.le hu.1.le, show t - t * u = t * (1 - u) by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc]
  have hpow : t * t ^ (α - 1) = t ^ α := by
    calc t * t ^ (α - 1) = t ^ (1 : ℝ) * t ^ (α - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (α - 1)) := (Real.rpow_add ht _ _).symm
      _ = t ^ α := by congr 1; ring
  rw [hpow]

/-! ### 3. Continuity and Bielecki-norm contraction of `quadrature` -/

private lemma continuousOn_quadrature {α c : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) : ContinuousOn (quadrature α c f) (Ici 0) := by
  let g : ℝ → ℝ := clippedLogistic ∘ f
  have hg_cont : ContinuousOn g (Ici 0) := clippedLogistic_continuous.comp_continuousOn hf
  have hker1 : IntegrableOn (kernel α) (Ioo (0 : ℝ) 1) := integrableOn_kernel_Ioo hα
  intro t₀ ht₀
  unfold quadrature
  apply ContinuousWithinAt.add continuousWithinAt_const
  by_cases ht0 : t₀ = 0
  · subst ht0
    have hzero : fractionalIntegral α g 0 = 0 := by
      unfold fractionalIntegral; rw [Ioo_self, setIntegral_empty]
    rw [ContinuousWithinAt, hzero]
    have hK_nn : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, kernel α u :=
      setIntegral_nonneg measurableSet_Ioo fun u hu => kernel_nonneg hα hu.1.le
    have hupper : Tendsto (fun t : ℝ => t ^ α * ((1 / 4) * ∫ u in Ioo (0 : ℝ) 1, kernel α u))
        (𝓝[Ici 0] 0) (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ => t ^ α) (𝓝[Ici 0] 0) (𝓝 ((0 : ℝ) ^ α)) :=
        (Real.continuous_rpow_const hα.le).continuousWithinAt
      rw [Real.zero_rpow hα.ne'] at hpow
      simpa using hpow.mul_const ((1 / 4) * ∫ u in Ioo (0 : ℝ) 1, kernel α u)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_nn : 0 ≤ t := ht
    rcases eq_or_lt_of_le ht_nn with rfl | htpos
    · simp [fractionalIntegral, Real.zero_rpow hα.ne']
    · rw [fractionalIntegral_eq_scaled htpos, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos htpos α)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg htpos.le α)
      have hle : |∫ u in Ioo (0 : ℝ) 1, kernel α u * g (t * (1 - u))| ≤
          ∫ u in Ioo (0 : ℝ) 1, (1 / 4) * kernel α u := by
        calc |∫ u in Ioo (0 : ℝ) 1, kernel α u * g (t * (1 - u))|
            ≤ ∫ u in Ioo (0 : ℝ) 1, ‖kernel α u * g (t * (1 - u))‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ u in Ioo (0 : ℝ) 1, (1 / 4) * kernel α u := by
              refine setIntegral_mono_on ?_ (hker1.const_mul (1 / 4)) measurableSet_Ioo fun u hu => ?_
              · refine (hker1.const_mul (1 / 4)).mono' ?_ ?_
                · have hmeas_g : AEStronglyMeasurable (fun u : ℝ => g (t * (1 - u)))
                      (volume.restrict (Ioo 0 1)) := by
                    have hc_on : ContinuousOn (fun u : ℝ => g (t * (1 - u))) (Ioo 0 1) :=
                      hg_cont.comp (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
                        (fun u hu => mul_nonneg htpos.le (sub_nonneg.mpr hu.2.le))
                    exact hc_on.aestronglyMeasurable measurableSet_Ioo
                  exact ((kernel_aestronglyMeasurable α).mono_measure
                    (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).mul hmeas_g |>.norm
                · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
                  dsimp only [g, Function.comp_apply]
                  rw [norm_norm, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg (kernel_nonneg hα hu.1.le),
                    abs_of_nonneg (clippedLogistic_nonneg _)]
                  nlinarith [clippedLogistic_le_quarter (f (t * (1 - u))), kernel_nonneg hα hu.1.le]
              · dsimp only [g, Function.comp_apply]
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hα hu.1.le),
                  abs_of_nonneg (clippedLogistic_nonneg _)]
                nlinarith [clippedLogistic_le_quarter (f (t * (1 - u))), kernel_nonneg hα hu.1.le]
      rw [integral_const_mul] at hle
      exact hle
  · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (Ne.symm ht0)
    have hev_eq : fractionalIntegral α g =ᶠ[𝓝[Ici 0] t₀]
        fun t => t ^ α * ∫ u in Ioo (0 : ℝ) 1, kernel α u * g (t * (1 - u)) := by
      have hmem : Ioi (0 : ℝ) ∈ 𝓝[Ici 0] t₀ :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht0_pos)
      filter_upwards [hmem] with t ht
      exact fractionalIntegral_eq_scaled ht g
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev_eq (fractionalIntegral_eq_scaled ht0_pos g)
    have hpow : ContinuousWithinAt (fun t : ℝ => t ^ α) (Ici 0) t₀ :=
      (Real.continuous_rpow_const hα.le).continuousWithinAt
    refine hpow.mul ?_
    refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := fun u => (1 / 4 : ℝ) * kernel α u) ?_ ?_ (hker1.const_mul (1 / 4)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hc_on : ContinuousOn (fun u : ℝ => g (t * (1 - u))) (Ioo 0 1) :=
        hg_cont.comp (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun u hu => mul_nonneg ht (sub_nonneg.mpr hu.2.le))
      exact ((kernel_aestronglyMeasurable α).mono_measure
        (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).mul
        (hc_on.aestronglyMeasurable measurableSet_Ioo)
    · filter_upwards [self_mem_nhdsWithin] with t _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      dsimp only [g, Function.comp_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hα hu.1.le),
        abs_of_nonneg (clippedLogistic_nonneg _)]
      nlinarith [clippedLogistic_le_quarter (f (t * (1 - u))), kernel_nonneg hα hu.1.le]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have harg : ContinuousWithinAt (fun t : ℝ => t * (1 - u)) (Ici 0) t₀ :=
        continuousWithinAt_id.mul continuousWithinAt_const
      have hmaps : MapsTo (fun t : ℝ => t * (1 - u)) (Ici 0) (Ici 0) :=
        fun t ht => mul_nonneg ht (sub_nonneg.mpr hu.2.le)
      have hcomp : ContinuousWithinAt (fun t : ℝ => g (t * (1 - u))) (Ici 0) t₀ :=
        ContinuousWithinAt.comp (f := fun t : ℝ => t * (1 - u)) (g := g)
          (hg_cont _ (mul_nonneg ht0_pos.le (sub_nonneg.mpr hu.2.le))) harg hmaps
      exact continuousWithinAt_const.mul hcomp

private lemma integrableOn_kernel_mul_clipped {α t : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) :
    IntegrableOn (fun r => kernel α r * clippedLogistic (f (t - r))) (Ioo 0 t) := by
  have hker := integrableOn_kernel_Ioo (t := t) hα
  refine (hker.const_mul (1 / 4)).mono' ?_ ?_
  · have hc_on : ContinuousOn (fun r => clippedLogistic (f (t - r))) (Ioo 0 t) :=
      (clippedLogistic_continuous.comp_continuousOn hf).comp
        (continuousOn_const.sub continuousOn_id) (fun r hr => sub_nonneg.mpr hr.2.le)
    exact ((kernel_aestronglyMeasurable α).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).mul
      (hc_on.aestronglyMeasurable measurableSet_Ioo)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hα hr.1.le),
      abs_of_nonneg (clippedLogistic_nonneg _)]
    nlinarith [clippedLogistic_le_quarter (f (t - r)), kernel_nonneg hα hr.1.le]

private lemma quadrature_contraction {α c M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfg : ∀ s ≥ 0, |f s - g s| ≤ M * Real.exp ((2 : ℝ) ^ (1 / α) * s)) :
    ∀ t ≥ 0, |quadrature α c f t - quadrature α c g t| ≤
      (M / 2) * Real.exp ((2 : ℝ) ^ (1 / α) * t) := by
  let lam : ℝ := (2 : ℝ) ^ (1 / α)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam_pow : lam ^ (-α) = 1 / 2 := by
    dsimp only [lam]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : 1 / α * (-α) = -1 := by field_simp [hα.ne']
    rw [hexp, Real.rpow_neg_one]
    norm_num
  intro t ht
  unfold quadrature fractionalIntegral
  simp only [Function.comp_apply]
  rw [add_sub_add_left_eq_sub, ← integral_sub
    (integrableOn_kernel_mul_clipped hα hf) (integrableOn_kernel_mul_clipped hα hg)]
  have hdom_int : IntegrableOn (fun r => M * Real.exp (lam * t) * (Real.exp (-(lam * r)) * kernel α r))
      (Ioo 0 t) :=
    ((integrableOn_exp_neg_mul_kernel hα hlam_pos).mono_set Ioo_subset_Ioi_self).const_mul _
  have hle : |∫ r in Ioo 0 t, (kernel α r * clippedLogistic (f (t - r)) -
        kernel α r * clippedLogistic (g (t - r)))| ≤
      ∫ r in Ioo 0 t, M * Real.exp (lam * t) * (Real.exp (-(lam * r)) * kernel α r) := by
    calc |∫ r in Ioo 0 t, (kernel α r * clippedLogistic (f (t - r)) -
            kernel α r * clippedLogistic (g (t - r)))|
        ≤ ∫ r in Ioo 0 t, ‖kernel α r * clippedLogistic (f (t - r)) -
            kernel α r * clippedLogistic (g (t - r))‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioo 0 t, M * Real.exp (lam * t) * (Real.exp (-(lam * r)) * kernel α r) := by
          refine setIntegral_mono_on
            ((integrableOn_kernel_mul_clipped hα hf).sub (integrableOn_kernel_mul_clipped hα hg)).norm
            hdom_int measurableSet_Ioo fun r hr => ?_
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (kernel_nonneg hα hr.1.le)]
          have h1 : |clippedLogistic (f (t - r)) - clippedLogistic (g (t - r))| ≤
              M * Real.exp (lam * (t - r)) :=
            (clippedLogistic_lip _ _).trans (hfg (t - r) (by linarith [hr.2]))
          have h2 : Real.exp (lam * (t - r)) = Real.exp (lam * t) * Real.exp (-(lam * r)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h2] at h1
          calc kernel α r * |clippedLogistic (f (t - r)) - clippedLogistic (g (t - r))|
              ≤ kernel α r * (M * (Real.exp (lam * t) * Real.exp (-(lam * r)))) :=
                mul_le_mul_of_nonneg_left h1 (kernel_nonneg hα hr.1.le)
            _ = M * Real.exp (lam * t) * (Real.exp (-(lam * r)) * kernel α r) := by ring
  rw [integral_const_mul] at hle
  have hint := integral_exp_neg_mul_kernel_Ioo_le (t := t) hα hlam_pos
  rw [hlam_pow] at hint
  have hprod : M * Real.exp (lam * t) * (∫ r in Ioo 0 t, Real.exp (-(lam * r)) * kernel α r) ≤
      (M / 2) * Real.exp (lam * t) := by
    have hnn : 0 ≤ M * Real.exp (lam * t) := mul_nonneg hM (Real.exp_pos _).le
    calc M * Real.exp (lam * t) * (∫ r in Ioo 0 t, Real.exp (-(lam * r)) * kernel α r)
        ≤ M * Real.exp (lam * t) * (1 / 2) := mul_le_mul_of_nonneg_left hint hnn
      _ = (M / 2) * Real.exp (lam * t) := by ring
  exact hle.trans hprod

/-! ### 4. Main proof -/

private theorem main_proof :
    ∀ α c : ℝ, 0 < α → α < 1 → 0 < c → c < 1 →
      IsLogisticSolution α c (globalFormula α c) ∧
      IsCaputoSolution α c (globalFormula α c) ∧
      (∀ t ≥ 0, Summable (fun n => ‖terms α c n t‖)) ∧
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        ‖globalFormula α c t - (quadrature α c)^[n] (fun _ => c) t‖ ≤
          Real.exp ((2 : ℝ) ^ (1 / α) * t) * (1 / 2 : ℝ) ^ n) ∧
      ∀ u : ℝ → ℝ, IsLogisticSolution α c u → EqOn u (globalFormula α c) (Ici 0) := by
  intro α c hα0 hα1 hc0 hc1
  let lam : ℝ := (2 : ℝ) ^ (1 / α)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam_pow : lam ^ (-α) = 1 / 2 := by
    dsimp only [lam]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : 1 / α * (-α) = -1 := by field_simp [hα0.ne']
    rw [hexp, Real.rpow_neg_one]
    norm_num
  let Q : (ℝ → ℝ) → (ℝ → ℝ) := quadrature α c
  let uN : ℕ → ℝ → ℝ := fun n => Q^[n] (fun _ => c)
  have huN_cont : ∀ n, ContinuousOn (uN n) (Ici 0) := by
    intro n
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      have heq : uN (n + 1) = Q (uN n) := Function.iterate_succ_apply' Q n (fun _ => c)
      rw [heq]
      exact continuousOn_quadrature hα0 ih
  have hterm_bd : ∀ n : ℕ, ∀ t ≥ 0, |terms α c n t| ≤ (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      unfold terms
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
      unfold quadrature fractionalIntegral
      simp only [Function.comp_apply]
      rw [add_sub_cancel_left]
      have hdom_int : IntegrableOn (fun r => (1 / 4) * Real.exp (lam * t) *
          (Real.exp (-(lam * r)) * kernel α r)) (Ioo 0 t) :=
        ((integrableOn_exp_neg_mul_kernel hα0 hlam_pos).mono_set Ioo_subset_Ioi_self).const_mul _
      have hle : |∫ r in Ioo 0 t, kernel α r * clippedLogistic c| ≤
          ∫ r in Ioo 0 t, (1 / 4) * Real.exp (lam * t) * (Real.exp (-(lam * r)) * kernel α r) := by
        calc |∫ r in Ioo 0 t, kernel α r * clippedLogistic c|
            ≤ ∫ r in Ioo 0 t, ‖kernel α r * clippedLogistic c‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ r in Ioo 0 t, (1 / 4) * Real.exp (lam * t) * (Real.exp (-(lam * r)) * kernel α r) := by
              refine setIntegral_mono_on
                ((integrableOn_kernel_Ioo hα0).mul_const (clippedLogistic c)).norm
                hdom_int measurableSet_Ioo fun r hr => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg hα0 hr.1.le),
                abs_of_nonneg (clippedLogistic_nonneg c)]
              have hexp1 : 1 ≤ Real.exp (lam * t) * Real.exp (-(lam * r)) := by
                rw [← Real.exp_add]
                exact Real.one_le_exp (by nlinarith [hr.2])
              have hc14 := clippedLogistic_le_quarter c
              have hk0 := kernel_nonneg hα0 hr.1.le
              nlinarith [clippedLogistic_nonneg c]
      rw [integral_const_mul] at hle
      have hint := integral_exp_neg_mul_kernel_Ioo_le (t := t) hα0 hlam_pos
      rw [hlam_pow] at hint
      have h1 : (1 / 4) * Real.exp (lam * t) *
          (∫ r in Ioo 0 t, Real.exp (-(lam * r)) * kernel α r) ≤
          (1 / 2) ^ 1 * Real.exp (lam * t) := by
        have hnn : 0 ≤ (1 / 4 : ℝ) * Real.exp (lam * t) := by positivity
        have h2 := mul_le_mul_of_nonneg_left hint hnn
        nlinarith [Real.exp_pos (lam * t)]
      exact hle.trans h1
    | succ n ih =>
      intro t ht
      have hstep : terms α c (n + 1) t = Q (uN (n + 1)) t - Q (uN n) t := by
        unfold terms uN Q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hstep]
      have hcon := quadrature_contraction (c := c) hα0 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (n + 1))
        (huN_cont (n + 1)) (huN_cont n) (fun s hs => ih s hs) t ht
      calc |Q (uN (n + 1)) t - Q (uN n) t|
          ≤ ((1 / 2 : ℝ) ^ (n + 1) / 2) * Real.exp (lam * t) := hcon
        _ = (1 / 2 : ℝ) ^ (n + 2) * Real.exp (lam * t) := by rw [pow_succ]; ring
  -- Conjunct 3: absolute summability
  have hsumm_norm : ∀ t ≥ 0, Summable (fun n => ‖terms α c n t‖) := by
    intro t ht
    have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam * t))) := by
      have hg : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_succ, mul_assoc] using (hg.mul_right ((1 / 2 : ℝ) * Real.exp (lam * t)))
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by simpa [Real.norm_eq_abs] using hterm_bd n t ht) hgeom
  have hsumm : ∀ t ≥ 0, Summable (fun n => terms α c n t) :=
    fun t ht => (hsumm_norm t ht).of_norm
  -- Partial sum telescoping: c + ∑_{k < n} terms α c k t = uN n t
  have hpart_sum : ∀ n t, c + ∑ k ∈ Finset.range n, terms α c k t = uN n t := by
    intro n t
    induction n with
    | zero => simp [uN]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      unfold terms uN Q
      ring
  -- Tail identity: globalFormula α c t - uN n t = ∑' k, terms α c (n + k) t
  have htail_eq : ∀ n t, 0 ≤ t →
      globalFormula α c t - uN n t = ∑' k, terms α c (n + k) t := by
    intro n t ht
    have hsplit := (hsumm t ht).sum_add_tsum_nat_add n
    unfold globalFormula
    rw [← hsplit, ← add_assoc, hpart_sum n t, add_sub_cancel_left]
    congr 1; funext k; rw [add_comm]
  -- Conjunct 4: exact exponential-geometric error bound
  have herr : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      ‖globalFormula α c t - uN n t‖ ≤ Real.exp (lam * t) * (1 / 2 : ℝ) ^ n := by
    intro n t ht
    rw [htail_eq n t ht]
    have hsn : Summable (fun k => ‖terms α c (n + k) t‖) :=
      (hsumm_norm t ht).comp_injective (add_right_injective n)
    have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k + 1) * Real.exp (lam * t))
        (Real.exp (lam * t) * (1 / 2 : ℝ) ^ n) := by
      have hg : HasSum (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) 2 := by
        have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
        norm_num at h
        exact h
      have h1 := hg.mul_left (((1 / 2 : ℝ) ^ (n + 1)) * Real.exp (lam * t))
      have heq : (fun k : ℕ => (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam * t) * (1 / 2 : ℝ) ^ k) =
          fun k : ℕ => (1 / 2 : ℝ) ^ (n + k + 1) * Real.exp (lam * t) := by
        funext k; rw [show n + k + 1 = (n + 1) + k by omega, pow_add]; ring
      rw [heq] at h1
      have hval : (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam * t) * 2 =
          Real.exp (lam * t) * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]; ring
      rwa [hval] at h1
    calc ‖∑' k, terms α c (n + k) t‖
        ≤ ∑' k, ‖terms α c (n + k) t‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k, (1 / 2 : ℝ) ^ (n + k + 1) * Real.exp (lam * t) :=
          hsn.tsum_le_tsum (fun k => by simpa [Real.norm_eq_abs] using hterm_bd (n + k) t ht)
            hgeom.summable
      _ = Real.exp (lam * t) * (1 / 2 : ℝ) ^ n := hgeom.tsum_eq
  -- Continuity of globalFormula on Ici 0 via locally uniform convergence on Icc 0 R
  let u : ℝ → ℝ := globalFormula α c
  have hu_cont : ContinuousOn u (Ici 0) := by
    intro t₀ ht₀
    let R : ℝ := t₀ + 1
    have hcont_Icc : ContinuousOn u (Icc 0 R) := by
      have hunif : TendstoUniformlyOn uN u atTop (Icc 0 R) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have hlim : Tendsto (fun n : ℕ => Real.exp (lam * R) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (Real.exp (lam * R))
        filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn t ht
        rw [dist_eq_norm]
        have h1 := herr n t ht.1
        have h2 : Real.exp (lam * t) ≤ Real.exp (lam * R) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le)
        have h3 : Real.exp (lam * t) * (1 / 2 : ℝ) ^ n ≤ Real.exp (lam * R) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        exact (h1.trans h3).trans_lt hn
      exact hunif.continuousOn ((Eventually.of_forall fun n =>
        (huN_cont n).mono Icc_subset_Ici_self).frequently)
    have hmem : Icc 0 R ∈ 𝓝[Ici 0] t₀ := by
      have hIio : Iio R ∈ 𝓝 t₀ := Iio_mem_nhds (by dsimp only [R]; linarith)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hIio] with x hx1 hx2
      exact ⟨hx1, hx2.le⟩
    exact (hcont_Icc t₀ ⟨ht₀, by dsimp only [R]; linarith⟩).mono_of_mem_nhdsWithin hmem
  -- Fixed-point equation u t = Q u t for all t ≥ 0
  have hu_fix : ∀ t ≥ 0, u t = Q u t := by
    intro t ht
    have hbd : ∀ n : ℕ, |u t - Q u t| ≤ Real.exp (lam * t) * (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 : |u t - uN (n + 1) t| ≤ Real.exp (lam * t) * (1 / 2 : ℝ) ^ (n + 1) := by
        simpa [Real.norm_eq_abs, u] using herr (n + 1) t ht
      have h2 : |uN (n + 1) t - Q u t| ≤ (Real.exp (lam * t) * (1 / 2 : ℝ) ^ n) / 2 := by
        have hstep : uN (n + 1) t = Q (uN n) t := congrFun (Function.iterate_succ_apply' Q n (fun _ => c)) t
        rw [hstep]
        have hc := quadrature_contraction (c := c) hα0 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n)
          (huN_cont n) hu_cont
          (fun s hs => by
            have := herr n s hs
            rw [Real.norm_eq_abs, abs_sub_comm] at this
            linarith) t ht
        linarith
      have htri : |u t - Q u t| ≤ |u t - uN (n + 1) t| + |uN (n + 1) t - Q u t| := by
        have := abs_add_le (u t - uN (n + 1) t) (uN (n + 1) t - Q u t)
        simpa [sub_add_sub_cancel] using this
      rw [pow_succ] at h1
      linarith
    have hlim : Tendsto (fun n : ℕ => Real.exp (lam * t) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (Real.exp (lam * t))
    have hle0 : |u t - Q u t| ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hbd)
    exact sub_eq_zero.mp (abs_le.mp hle0 |>.1 |> fun h1 =>
      le_antisymm (abs_le.mp hle0).2 (by linarith))
  -- Range bound: u t ∈ Icc 0 1 for all t ≥ 0
  have hu_ge_c : ∀ t ≥ 0, c ≤ u t := by
    intro t ht
    rw [hu_fix t ht]
    unfold Q quadrature fractionalIntegral
    have hnn : 0 ≤ ∫ r in Ioo 0 t, kernel α r * clippedLogistic (u (t - r)) :=
      setIntegral_nonneg measurableSet_Ioo fun r hr =>
        mul_nonneg (kernel_nonneg hα0 hr.1.le) (clippedLogistic_nonneg _)
    simp only [Function.comp_apply]
    linarith
  have hu0 : u 0 = c := by
    rw [hu_fix 0 le_rfl]
    unfold Q quadrature fractionalIntegral
    rw [Ioo_self, setIntegral_empty, add_zero]
  have hu_le_one : ∀ t ≥ 0, u t ≤ 1 := by
    intro t ht
    by_contra hgt
    have hgt' : 1 < u t := lt_of_not_ge hgt
    let S : Set ℝ := {s ∈ Icc 0 t | u s ≤ 1}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, by rw [hu0]; exact hc1.le⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
    have hS_closed : IsClosed S := by
      have h1 : S = Icc 0 t ∩ u ⁻¹' Iic 1 := by ext s; rfl
      rw [h1]
      exact (hu_cont.mono (fun _ hx => hx.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_0 : 0 ≤ t₀ := ht₀_mem.1.1
    have ht₀_le : t₀ ≤ t := ht₀_mem.1.2
    have hu_t₀ : u t₀ ≤ 1 := ht₀_mem.2
    have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_le (fun h => by rw [h] at hu_t₀; linarith)
    -- On Ioo t₀ t, u s > 1 so clippedLogistic (u s) = 0
    have hzero_tail : ∀ s ∈ Ioo t₀ t, clippedLogistic (u s) = 0 := by
      intro s hs
      have hnotS : s ∉ S := fun hmem => not_lt_of_ge (le_csSup hS_bdd hmem) hs.1
      have hgt1 : 1 < u s := by
        by_contra hle1
        exact hnotS ⟨⟨by linarith [hs.1], hs.2.le⟩, le_of_not_gt hle1⟩
      exact clippedLogistic_of_ge_one hgt1.le
    -- Rewrite u t using s = t - r on Ioo 0 t
    have hut_eq : u t = c + ∫ s in Ioo 0 t, kernel α (t - s) * clippedLogistic (u s) := by
      rw [hu_fix t ht]
      unfold Q quadrature fractionalIntegral
      congr 1
      have := integral_comp_sub_Ioo t (fun s => kernel α (t - s) * clippedLogistic (u s))
      simpa [sub_sub_cancel] using this
    have hut0_eq : u t₀ = c + ∫ s in Ioo 0 t₀, kernel α (t₀ - s) * clippedLogistic (u s) := by
      rw [hu_fix t₀ ht₀_0]
      unfold Q quadrature fractionalIntegral
      congr 1
      have := integral_comp_sub_Ioo t₀ (fun s => kernel α (t₀ - s) * clippedLogistic (u s))
      simpa [sub_sub_cancel] using this
    have hint_t : IntegrableOn (fun s => kernel α (t - s) * clippedLogistic (u s)) (Ioo 0 t) := by
      have h1 := integrableOn_kernel_mul_clipped (t := t) hα0 hu_cont
      -- Transfer via indicator and translation/reflection
      rw [← integrable_indicator_iff measurableSet_Ioo]
      rw [← integrable_indicator_iff measurableSet_Ioo] at h1
      have h2 := h1.comp_sub_left t
      refine h2.congr (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Ioo 0 t
      · have hts : t - s ∈ Ioo 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem hts, sub_sub_cancel]
      · have hts : t - s ∉ Ioo 0 t := fun hm => hs ⟨by linarith [hm.2], by linarith [hm.1]⟩
        simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hts]
    have hint_t0 : IntegrableOn (fun s => kernel α (t₀ - s) * clippedLogistic (u s)) (Ioo 0 t₀) := by
      have h1 := integrableOn_kernel_mul_clipped (t := t₀) hα0 hu_cont
      rw [← integrable_indicator_iff measurableSet_Ioo]
      rw [← integrable_indicator_iff measurableSet_Ioo] at h1
      have h2 := h1.comp_sub_left t₀
      refine h2.congr (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Ioo 0 t₀
      · have hts : t₀ - s ∈ Ioo 0 t₀ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem hts, sub_sub_cancel]
      · have hts : t₀ - s ∉ Ioo 0 t₀ := fun hm => hs ⟨by linarith [hm.2], by linarith [hm.1]⟩
        simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hts]
    -- Integral over Ioo 0 t equals integral over Ioo 0 t₀ (integrand vanishes on Ioo t₀ t, {t₀} has measure 0)
    have hrestrict_eq : (∫ s in Ioo 0 t, kernel α (t - s) * clippedLogistic (u s)) =
        ∫ s in Ioo 0 t₀, kernel α (t - s) * clippedLogistic (u s) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hne_t0 : ∀ᵐ s : ℝ, s ≠ t₀ := by
        rw [ae_iff]; simp
      filter_upwards [hne_t0] with s hs
      by_cases h1 : s ∈ Ioo 0 t₀
      · have h2 : s ∈ Ioo 0 t := ⟨h1.1, h1.2.trans ht₀_lt⟩
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · simp only [Set.indicator_of_notMem h1]
        by_cases h2 : s ∈ Ioo 0 t
        · have hgt_t0 : t₀ < s := lt_of_le_of_ne
            (le_of_not_gt fun hlt => h1 ⟨h2.1, hlt⟩) hs.symm
          rw [Set.indicator_of_mem h2, hzero_tail s ⟨hgt_t0, h2.2⟩, mul_zero]
        · rw [Set.indicator_of_notMem h2]
    have hint_t_sub : IntegrableOn (fun s => kernel α (t - s) * clippedLogistic (u s)) (Ioo 0 t₀) :=
      hint_t.mono_set (Ioo_subset_Ioo_right ht₀_lt.le)
    have hmono : (∫ s in Ioo 0 t₀, kernel α (t - s) * clippedLogistic (u s)) ≤
        ∫ s in Ioo 0 t₀, kernel α (t₀ - s) * clippedLogistic (u s) := by
      refine setIntegral_mono_on hint_t_sub hint_t0 measurableSet_Ioo fun s hs => ?_
      refine mul_le_mul_of_nonneg_right ?_ (clippedLogistic_nonneg _)
      unfold kernel
      refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hα0).le
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hs.2]) (by linarith) (by linarith)
    linarith
  have hu_icc : ∀ t ≥ 0, u t ∈ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨le_trans hc0.le (hu_ge_c t ht), hu_le_one t ht⟩
  -- Conjunct 1: IsLogisticSolution α c u
  have hu_sol : IsLogisticSolution α c u := by
    refine ⟨hu_cont, hu_icc, fun t ht => ?_⟩
    rw [hu_fix t ht]
    unfold Q quadrature fractionalIntegral
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [Function.comp_apply]
    rw [clippedLogistic_eq_logistic (hu_icc (t - r) (by linarith [hr.2]))]
  -- Conjunct 5: Uniqueness
  have huniq : ∀ v : ℝ → ℝ, IsLogisticSolution α c v → EqOn v u (Ici 0) := by
    intro v hv t ht
    have hv_fix : ∀ s ≥ 0, v s = Q v s := by
      intro s hs
      rw [hv.2.2 s hs]
      unfold Q quadrature fractionalIntegral
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp only [Function.comp_apply]
      rw [clippedLogistic_eq_logistic (hv.2.1 (s - r) (by linarith [hr.2]))]
    have hstep : ∀ n : ℕ, ∀ s ≥ 0, |v s - u s| ≤ (1 / 2 : ℝ) ^ n * Real.exp (lam * s) := by
      intro n
      induction n with
      | zero =>
        intro s hs
        have hvs := hv.2.1 s hs
        have hus := hu_icc s hs
        have h1 : |v s - u s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hvs.1, hvs.2, hus.1, hus.2]
        have h2 : 1 ≤ Real.exp (lam * s) := Real.one_le_exp (mul_nonneg hlam_pos.le hs)
        simpa using h1.trans h2
      | succ n ih =>
        intro s hs
        rw [hv_fix s hs, hu_fix s hs]
        have hcon := quadrature_contraction (c := c) hα0 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n)
          hv.1 hu_cont ih s hs
        calc |Q v s - Q u s| ≤ ((1 / 2 : ℝ) ^ n / 2) * Real.exp (lam * s) := hcon
          _ = (1 / 2 : ℝ) ^ (n + 1) * Real.exp (lam * s) := by rw [pow_succ]; ring
    have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * Real.exp (lam * t)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).mul_const (Real.exp (lam * t))
    have hle0 : |v t - u t| ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall fun n => hstep n t ht)
    exact sub_eq_zero.mp (le_antisymm (abs_le.mp hle0).2 (by linarith [(abs_le.mp hle0).1]))
  -- Conjunct 2: IsCaputoSolution α c u via Tonelli
  have hu_caputo : IsCaputoSolution α c u := by
    refine ⟨hu0, fun p hp => ?_⟩
    have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-(p * t))) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x)) 0 hp).mpr
        (by
          have hG := Real.GammaIntegral_convergent zero_lt_one
          simpa using hG)
    have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) = p⁻¹ := by
      have hG1 : ∫ x in Ioi (0 : ℝ), Real.exp (-x) = 1 := by
        have h := Real.Gamma_eq_integral zero_lt_one
        rw [Real.Gamma_one] at h
        simpa using h.symm
      have h1 := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0 hp
      simpa [mul_zero, hG1] using h1
    have hu_int : IntegrableOn (fun t : ℝ => Real.exp (-(p * t)) * u t) (Ioi 0) := by
      refine hexp_int.mono' ?_ ?_
      · exact (continuousOn_id.const_mul p |>.neg.rexp.mul
          (hu_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h := hu_icc t ht.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h.1]
        nlinarith [Real.exp_pos (-(p * t)), h.2]
    have hlog_int : IntegrableOn (fun t : ℝ => Real.exp (-(p * t)) * (logistic ∘ u) t) (Ioi 0) := by
      refine (hexp_int.const_mul (1 / 4)).mono' ?_ ?_
      · have hlc : ContinuousOn (logistic ∘ u) (Ioi 0) :=
          ((continuous_id.mul (continuous_const.sub continuous_id)).comp_continuousOn
            (hu_cont.mono Ioi_subset_Ici_self))
        exact (continuousOn_id.const_mul p |>.neg.rexp.mul hlc).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h := hu_icc t ht.le
        have hcl := clippedLogistic_eq_logistic h
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        simp only [Function.comp_apply]
        rw [← hcl, abs_of_nonneg (clippedLogistic_nonneg _)]
        nlinarith [Real.exp_pos (-(p * t)), clippedLogistic_le_quarter (u t)]
    have hdiff_eq : laplace p u - c / p =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * (u t - c) := by
      unfold laplace
      have hcp : c / p = ∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * c := by
        rw [integral_mul_const, hexp_val, div_eq_mul_inv, mul_comm]
      rw [hcp, ← integral_sub hu_int (hexp_int.mul_const c)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    have hdiff_nn : 0 ≤ laplace p u - c / p := by
      rw [hdiff_eq]
      exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.exp_pos _).le (by linarith [hu_ge_c t ht.le])
    have hlog_nn : 0 ≤ laplace p (logistic ∘ u) := by
      unfold laplace
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have h := hu_icc t ht.le
      simp only [Function.comp_apply]
      rw [← clippedLogistic_eq_logistic h]
      exact mul_nonneg (Real.exp_pos _).le (clippedLogistic_nonneg _)
    -- Convert to ENNReal lintegral and apply Tonelli
    have htonelli : ENNReal.ofReal (laplace p u - c / p) =
        ENNReal.ofReal (p ^ (-α)) * ENNReal.ofReal (laplace p (logistic ∘ u)) := by
      rw [hdiff_eq]
      have h1 : ENNReal.ofReal (∫ t in Ioi (0 : ℝ), Real.exp (-(p * t)) * (u t - c)) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(p * t)) * (u t - c)) := by
        have hint_diff : IntegrableOn (fun t : ℝ => Real.exp (-(p * t)) * (u t - c)) (Ioi 0) := by
          have := hu_int.sub (hexp_int.mul_const c)
          exact this.congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
        exact ofReal_integral_eq_lintegral_ofReal hint_diff
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact mul_nonneg (Real.exp_pos _).le (by linarith [hu_ge_c t ht.le]))
      rw [h1]
      -- Expand u t - c as inner lintegral over Ioo 0 t
      have hinner : ∀ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(p * t)) * (u t - c)) =
            ∫⁻ r in Ioi (0 : ℝ),
              if r < t then
                ENNReal.ofReal (Real.exp (-(p * t)) * (kernel α r * (logistic ∘ u) (t - r)))
              else 0 := by
        intro t ht
        have huc : Real.exp (-(p * t)) * (u t - c) =
            ∫ r in Ioo 0 t, Real.exp (-(p * t)) * (kernel α r * (logistic ∘ u) (t - r)) := by
          have hsol := hu_sol.2.2 t ht.le
          unfold fractionalIntegral at hsol
          rw [show u t - c = ∫ r in Ioo 0 t, kernel α r * (logistic ∘ u) (t - r) by linarith]
          rw [← integral_const_mul]
        rw [huc]
        have hint_r : IntegrableOn (fun r => Real.exp (-(p * t)) *
            (kernel α r * (logistic ∘ u) (t - r))) (Ioo 0 t) := by
          have h0 : IntegrableOn (fun r => Real.exp (-(p * t)) *
              (kernel α r * clippedLogistic (u (t - r)))) (Ioo 0 t) :=
            (integrableOn_kernel_mul_clipped (t := t) hα0 hu_cont).const_mul (Real.exp (-(p * t)))
          refine h0.congr_fun (fun r hr => ?_) measurableSet_Ioo
          simp only [Function.comp_apply]
          rw [clippedLogistic_eq_logistic (hu_icc (t - r) (by linarith [hr.2]))]
        rw [ofReal_integral_eq_lintegral_ofReal hint_r
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
              simp only [Function.comp_apply]
              rw [← clippedLogistic_eq_logistic (hu_icc (t - r) (by linarith [hr.2]))]
              exact mul_nonneg (Real.exp_pos _).le
                (mul_nonneg (kernel_nonneg hα0 hr.1.le) (clippedLogistic_nonneg _)))]
        -- Replace restriction to Ioo 0 t by restriction to Ioi 0 with if r < t
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
        congr 1; funext r
        by_cases h0 : 0 < r
        · by_cases hlt : r < t
          · simp [Set.indicator_of_mem (show r ∈ Ioo 0 t from ⟨h0, hlt⟩),
              Set.indicator_of_mem (show r ∈ Ioi 0 from h0), hlt]
          · simp [Set.indicator_of_mem (show r ∈ Ioi 0 from h0), hlt]
        · simp [Set.indicator_of_notMem (show r ∉ Ioo 0 t from fun h => h0 h.1),
            Set.indicator_of_notMem (show r ∉ Ioi 0 from h0)]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      -- Swap order of integration via Tonelli (lintegral_lintegral_swap)
      let F : ℝ → ℝ → ℝ≥0∞ := fun t r =>
        if r < t then
          ENNReal.ofReal (Real.exp (-(p * t)) * (kernel α r * (logistic ∘ u) (t - r)))
        else 0
      have hF_meas : AEMeasurable (Function.uncurry F)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have hopen : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
          measurableSet_lt measurable_snd measurable_fst
        have hcont_u : ContinuousOn (fun q : ℝ × ℝ => (logistic ∘ u) (q.1 - q.2))
            {q : ℝ × ℝ | q.2 < q.1} := by
          have hlc : ContinuousOn (logistic ∘ u) (Ici 0) :=
            (continuous_id.mul (continuous_const.sub continuous_id)).comp_continuousOn hu_cont
          exact hlc.comp (continuousOn_fst.sub continuousOn_snd) (fun q hq => by
            show (0 : ℝ) ≤ q.1 - q.2
            have : q.2 < q.1 := hq; linarith)
        have hm1 : AEMeasurable (fun q : ℝ × ℝ =>
            ENNReal.ofReal (Real.exp (-(p * q.1)) * (kernel α q.2 * (logistic ∘ u) (q.1 - q.2))))
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) |>.restrict {q | q.2 < q.1}) := by
          have hm_exp : Measurable (fun q : ℝ × ℝ => Real.exp (-(p * q.1))) :=
            Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_fst).neg)
          have hm_ker : Measurable (fun q : ℝ × ℝ => kernel α q.2) := by
            unfold kernel; exact (measurable_snd.pow_const (α - 1)).div_const _
          have hm_u : AEMeasurable (fun q : ℝ × ℝ => (logistic ∘ u) (q.1 - q.2))
              ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) |>.restrict {q | q.2 < q.1}) :=
            (hcont_u.aestronglyMeasurable hopen).aemeasurable
          exact (hm_exp.aemeasurable.mul (hm_ker.aemeasurable.mul hm_u)).ennreal_ofReal
        have hind : Function.uncurry F = Set.indicator {q : ℝ × ℝ | q.2 < q.1}
            (fun q => ENNReal.ofReal (Real.exp (-(p * q.1)) * (kernel α q.2 * (logistic ∘ u) (q.1 - q.2)))) := by
          funext ⟨t, r⟩; simp [F, Set.indicator_apply]
        rw [hind]
        exact (aemeasurable_indicator_iff hopen).mpr hm1
      change ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), F t r = _
      rw [MeasureTheory.lintegral_lintegral_swap hF_meas]
      -- Evaluate inner integral over t > r by shifting t = s + r
      have hshift : ∀ r ∈ Ioi (0 : ℝ),
          (∫⁻ t in Ioi (0 : ℝ), F t r) =
            ENNReal.ofReal (Real.exp (-(p * r)) * kernel α r) *
              ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(p * s)) * (logistic ∘ u) s) := by
        intro r hr
        have hsub : (∫⁻ t in Ioi (0 : ℝ), F t r) =
            ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-(p * r)) * kernel α r) *
                ENNReal.ofReal (Real.exp (-(p * s)) * (logistic ∘ u) s) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          rw [← MeasureTheory.lintegral_add_right_eq_self _ r]
          congr 1; funext s
          by_cases hs : 0 < s
          · have hsr : 0 < s + r := add_pos hs hr
            have hlt : r < s + r := by linarith
            simp only [Set.indicator_of_mem (show s + r ∈ Ioi (0 : ℝ) from hsr),
              Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), F, if_pos hlt, add_sub_cancel_right]
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (kernel_nonneg hα0 hr.le))]
            congr 1
            have hexp : Real.exp (-(p * (s + r))) = Real.exp (-(p * r)) * Real.exp (-(p * s)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; ring
          · have hnotlt : ¬ r < s + r := by linarith
            simp only [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
            by_cases hsr : 0 < s + r
            · simp only [Set.indicator_of_mem (show s + r ∈ Ioi (0 : ℝ) from hsr), F, if_neg hnotlt]
            · simp [Set.indicator_of_notMem (show s + r ∉ Ioi (0 : ℝ) from hsr)]
        rw [hsub, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [setLIntegral_congr_fun measurableSet_Ioi hshift, lintegral_mul_const' _ _]
      · congr 1
        · rw [← integral_exp_neg_mul_kernel hα0 hp]
          exact ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_kernel hα0 hp)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                exact mul_nonneg (Real.exp_pos _).le (kernel_nonneg hα0 hr.le)) |>.symm
        · unfold laplace
          exact ofReal_integral_eq_lintegral_ofReal hlog_int
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                simp only [Function.comp_apply]
                rw [← clippedLogistic_eq_logistic (hu_icc s hs.le)]
                exact mul_nonneg (Real.exp_pos _).le (clippedLogistic_nonneg _)) |>.symm
      · have hlog_ofReal : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(p * s)) * (logistic ∘ u) s)) =
            ENNReal.ofReal (laplace p (logistic ∘ u)) := by
          unfold laplace
          exact (ofReal_integral_eq_lintegral_ofReal hlog_int
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                simp only [Function.comp_apply]
                rw [← clippedLogistic_eq_logistic (hu_icc s hs.le)]
                exact mul_nonneg (Real.exp_pos _).le (clippedLogistic_nonneg _))).symm
        rw [hlog_ofReal]
        exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)] at htonelli
    have hreal : laplace p u - c / p = p ^ (-α) * laplace p (logistic ∘ u) := by
      have h := congrArg ENNReal.toReal htonelli
      rwa [ENNReal.toReal_ofReal hdiff_nn,
        ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hp.le _) hlog_nn)] at h
    rw [hreal, ← mul_assoc, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, one_mul]
  exact ⟨hu_sol, hu_caputo, hsumm_norm, herr, huniq⟩

end OMA.P_arxiv_2105_00779

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00779.main :=
  OMA.P_arxiv_2105_00779.main_proof
