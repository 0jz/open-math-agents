import OMAStatements.S_arxiv_2111_02285
import Mathlib

open OMA.S_arxiv_2111_02285 Filter Set

/-- The set of poles is closed (the eigenvalues tend to infinity), so its complement is open. -/
lemma OMA.aux_isOpen_poleFree (ev : ℕ → ℝ) (h : Tendsto ev atTop atTop) :
    IsOpen (poleFree ev) := by
  unfold poleFree
  rw [isOpen_compl_iff]
  have hp : IsProperMap (fun n : ℕ => -(ev n : ℂ)) := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨continuous_of_discreteTopology, ?_⟩
    rw [cocompact_eq_atTop, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hfun : (fun n : ℕ => ‖-(ev n : ℂ)‖) = fun n => |ev n| := by
      funext n
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [hfun]
    exact tendsto_abs_atTop_atTop.comp h
  exact hp.isClosedMap.isClosed_range

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285.main := by
  intro I _ ev a left right hpos htop hlr hsum hsum2
  have hopen : IsOpen (poleFree ev) := OMA.aux_isOpen_poleFree ev htop
  -- (a) uniform convergence on each disk away from the poles
  have h1 : ∀ k (R : ℝ), 0 < R →
      TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, spectralTerm ev a k n s)
        (fun s => ∑' n, spectralTerm ev a k n s) atTop (Metric.ball 0 R ∩ poleFree ev) := by
    intro k R hR
    apply tendstoUniformlyOn_tsum_nat_eventually (u := fun n => 2 * ‖a k n‖)
      ((hsum k).mul_left 2)
    filter_upwards [htop.eventually_ge_atTop (2 * R)] with n hn x hx
    have hxR : ‖x‖ < R := by simpa using hx.1
    have hl : 0 < ev n := hpos n
    have hden : ev n / 2 ≤ ‖x + (ev n : ℂ)‖ := by
      have h1 : ‖(ev n : ℂ)‖ - ‖x‖ ≤ ‖x + (ev n : ℂ)‖ := by
        have h2 := norm_sub_norm_le (x + (ev n : ℂ)) x
        rw [add_sub_cancel_left] at h2
        have h3 := norm_sub_norm_le (ev n : ℂ) (x + (ev n : ℂ))
        have h4 : ‖(ev n : ℂ)‖ ≤ ‖x + (ev n : ℂ)‖ + ‖x‖ := by
          calc ‖(ev n : ℂ)‖ = ‖(x + (ev n : ℂ)) - x‖ := by rw [add_sub_cancel_left]
            _ ≤ ‖x + (ev n : ℂ)‖ + ‖x‖ := norm_sub_le _ _
        linarith
      rw [Complex.norm_real, Real.norm_of_nonneg hl.le] at h1
      linarith
    have hle : ev n / ‖x + (ev n : ℂ)‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    unfold spectralTerm
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl.le,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  -- each term is holomorphic away from the poles
  have hterm : ∀ k n, DifferentiableOn ℂ (fun s => spectralTerm ev a k n s) (poleFree ev) := by
    intro k n s hs
    have hne : s + (ev n : ℂ) ≠ 0 := by
      intro h0
      exact hs ⟨n, (eq_neg_of_add_eq_zero_left h0).symm⟩
    apply DifferentiableAt.differentiableWithinAt
    unfold spectralTerm
    fun_prop (disch := exact hne)
  -- (b) holomorphy of the inner series away from the poles
  have h2 : ∀ k, DifferentiableOn ℂ (fun s => ∑' n, spectralTerm ev a k n s) (poleFree ev) := by
    intro k
    have hloc : TendstoLocallyUniformlyOn
        (fun N s => ∑ n ∈ Finset.range N, spectralTerm ev a k n s)
        (fun s => ∑' n, spectralTerm ev a k n s) atTop (poleFree ev) := by
      intro u hu x hx
      refine ⟨Metric.ball 0 (‖x‖ + 1) ∩ poleFree ev, ?_, ?_⟩
      · refine Filter.inter_mem (mem_nhdsWithin_of_mem_nhds ?_) self_mem_nhdsWithin
        exact Metric.isOpen_ball.mem_nhds (by simp)
      · exact h1 k (‖x‖ + 1) (by positivity) u hu
    exact hloc.differentiableOn
      (Eventually.of_forall fun N => DifferentiableOn.fun_sum fun n _ => hterm k n) hopen
  -- (c) analyticity on the right half-plane
  have hH : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : {s : ℂ | 0 < s.re} ⊆ poleFree ev := by
    rintro s hs ⟨n, rfl⟩
    have hs' : (0 : ℝ) < (-(ev n : ℂ)).re := hs
    rw [Complex.neg_re, Complex.ofReal_re] at hs'
    linarith [hpos n]
  have hbound : ∀ k (s : ℂ), 0 < s.re →
      ‖∑' n, spectralTerm ev a k n s‖ ≤ ∑' n, ‖a k n‖ := by
    intro k s hs
    apply tsum_of_norm_bounded (hsum k).hasSum
    intro n
    have hq : ‖(ev n : ℂ) / (s + (ev n : ℂ))‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos n).le]
      have hre : ev n ≤ ‖s + (ev n : ℂ)‖ := by
        have h5 : (s + (ev n : ℂ)).re ≤ ‖s + (ev n : ℂ)‖ := Complex.re_le_norm _
        rw [Complex.add_re, Complex.ofReal_re] at h5
        linarith
      exact div_le_one_of_le₀ hre (norm_nonneg _)
    unfold spectralTerm
    rw [norm_mul, Complex.norm_real]
    calc ‖a k n‖ * ‖(ev n : ℂ) / (s + (ev n : ℂ))‖ ≤ ‖a k n‖ * 1 :=
          mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ = ‖a k n‖ := mul_one _
  have hexp : ∀ (t : ℝ) (s : ℂ), 0 ≤ t → 0 < s.re → ‖Complex.exp (-(t : ℂ) * s)‖ ≤ 1 := by
    intro t s ht hs
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-(t : ℂ) * s).re = -(t * s.re) := by simp
    rw [hre]
    have := mul_nonneg ht hs.le
    linarith
  refine ⟨h1, h2, ?_⟩
  apply DifferentiableOn.analyticOnNhd _ hH
  refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k => 2 * ∑' n, ‖a k n‖)
    (hsum2.mul_left 2) ?_ hH ?_
  · intro k
    apply DifferentiableOn.mul
    · fun_prop
    · exact (h2 k).mono hsub
  · intro k s hs
    have hs' : 0 < s.re := hs
    have hg := hbound k s hs'
    have hd : ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖ ≤ 2 := by
      calc ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖
          ≤ ‖Complex.exp (-(left k : ℂ) * s)‖ + ‖Complex.exp (-(right k : ℂ) * s)‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hexp _ s (hlr k).1 hs') (hexp _ s (hlr k).2 hs')
        _ = 2 := by norm_num
    rw [norm_mul]
    exact mul_le_mul hd hg (norm_nonneg _) (by norm_num)
