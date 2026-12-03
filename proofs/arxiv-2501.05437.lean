import OMAStatements.S_arxiv_2501_05437

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hf hlim
  obtain ⟨T0', hT0'⟩ := Filter.eventually_atTop.mp hf
  set T0 : ℝ := max T0' 1
  have hT0_pos : 0 < T0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hderiv : ∀ t, T0 ≤ t → HasDerivAt f (f' t) t :=
    fun t ht => hT0' t (le_trans (le_max_left _ _) ht)
  have h1mν_neg : 1 - ν < 0 := by linarith
  have h1mν_ne : 1 - ν ≠ 0 := ne_of_lt h1mν_neg
  let g : ℝ → ℝ := fun x => x ^ (1 - ν) / (1 - ν)
  have hg_deriv : ∀ x, 0 < x → HasDerivAt g (x ^ (-ν)) x := fun x hx => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - ν)) ((1 - ν) * x ^ (1 - ν - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
    have h2 : HasDerivAt g (((1 - ν) * x ^ (1 - ν - 1)) / (1 - ν)) x := h1.div_const (1 - ν)
    have hsimp : ((1 - ν) * x ^ (1 - ν - 1)) / (1 - ν) = x ^ (-ν) := by
      rw [mul_div_cancel_left₀ _ h1mν_ne]
      congr 1; ring
    rwa [hsimp] at h2
  have hmvt : ∀ t s, T0 ≤ t → t < s →
      ∃ c ∈ Set.Ioo t s, f s - f t = (c ^ ν * f' c) * (s ^ (1 - ν) - t ^ (1 - ν)) / (1 - ν) := by
    intro t s ht hts
    have hf_cont : ContinuousOn f (Set.Icc t s) := fun x hx =>
      (hderiv x (le_trans ht hx.1)).continuousAt.continuousWithinAt
    have hf_d : ∀ x ∈ Set.Ioo t s, HasDerivAt f (f' x) x := fun x hx =>
      hderiv x (le_trans ht (le_of_lt hx.1))
    have hg_cont : ContinuousOn g (Set.Icc t s) := fun x hx =>
      (hg_deriv x (lt_of_lt_of_le hT0_pos (le_trans ht hx.1))).continuousAt.continuousWithinAt
    have hg_d : ∀ x ∈ Set.Ioo t s, HasDerivAt g (x ^ (-ν)) x := fun x hx =>
      hg_deriv x (lt_of_lt_of_le hT0_pos (le_trans ht (le_of_lt hx.1)))
    obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hts hf_cont hf_d
      g (fun x => x ^ (-ν)) hg_cont hg_d
    refine ⟨c, hc, ?_⟩
    have hc_pos : 0 < c := lt_of_lt_of_le hT0_pos (le_trans ht (le_of_lt hc.1))
    have hpow : c ^ (-ν) * c ^ ν = 1 := by
      rw [← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero]
    calc f s - f t = (f s - f t) * (c ^ (-ν) * c ^ ν) := by rw [hpow, mul_one]
      _ = (f s - f t) * c ^ (-ν) * c ^ ν := by ring
      _ = (g s - g t) * f' c * c ^ ν := by rw [← heq]
      _ = (c ^ ν * f' c) * (s ^ (1 - ν) - t ^ (1 - ν)) / (1 - ν) := by
          dsimp only [g]; ring
  have hrpow_zero : Tendsto (fun x : ℝ => x ^ (1 - ν)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show 0 < ν - 1 by linarith)
    have heq : (fun x : ℝ => x ^ (-(ν - 1))) = fun x : ℝ => x ^ (1 - ν) := by
      ext x; congr 1; ring
    rwa [heq] at h
  have hcauchy : Cauchy (Filter.map f atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    obtain ⟨T1', hT1'⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    set T1 : ℝ := max T0 T1'
    have hbd : ∀ c, T1 ≤ c → |c ^ ν * f' c| ≤ |a| + 1 := fun c hc => by
      have h1 : |c ^ ν * f' c - a| < 1 := by
        simpa [Real.dist_eq] using hT1' c (le_trans (le_max_right _ _) hc)
      have h2 := abs_sub_abs_le_abs_sub (c ^ ν * f' c) a
      linarith
    have hδ_pos : 0 < ε * (ν - 1) / (2 * (|a| + 1)) := by
      have : 0 < |a| + 1 := by positivity
      have : 0 < ν - 1 := by linarith
      positivity
    obtain ⟨T2', hT2'⟩ := Metric.tendsto_atTop.mp hrpow_zero (ε * (ν - 1) / (2 * (|a| + 1))) hδ_pos
    set M : ℝ := max T1 T2'
    refine ⟨f '' Set.Ici M, Filter.image_mem_map (Filter.Ici_mem_atTop M), ?_⟩
    rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
    have hdiff_bound : ∀ u v, M ≤ u → u < v → |f v - f u| < ε := fun u v hu huv => by
      have hu0 : T0 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu)
      obtain ⟨c, hc, heq⟩ := hmvt u v hu0 huv
      have hc1 : T1 ≤ c := le_trans (le_max_left _ _) (le_trans hu (le_of_lt hc.1))
      have hcb := hbd c hc1
      have hu_pos : 0 < u := lt_of_lt_of_le hT0_pos hu0
      have hv_pos : 0 < v := lt_trans hu_pos huv
      have hu_rpow_pos : 0 < u ^ (1 - ν) := Real.rpow_pos_of_pos hu_pos _
      have hv_rpow_pos : 0 < v ^ (1 - ν) := Real.rpow_pos_of_pos hv_pos _
      have hu_lt : u ^ (1 - ν) < ε * (ν - 1) / (2 * (|a| + 1)) := by
        have h := hT2' u (le_trans (le_max_right _ _) hu)
        rw [Real.dist_eq, sub_zero, abs_of_pos hu_rpow_pos] at h
        exact h
      have hv_lt : v ^ (1 - ν) < ε * (ν - 1) / (2 * (|a| + 1)) := by
        have h := hT2' v (le_trans (le_max_right _ _) (le_trans hu (le_of_lt huv)))
        rw [Real.dist_eq, sub_zero, abs_of_pos hv_rpow_pos] at h
        exact h
      rw [heq, abs_div, abs_mul, abs_of_neg h1mν_neg]
      have hsub_le : |v ^ (1 - ν) - u ^ (1 - ν)| ≤ v ^ (1 - ν) + u ^ (1 - ν) := by
        calc |v ^ (1 - ν) - u ^ (1 - ν)|
            ≤ |v ^ (1 - ν)| + |u ^ (1 - ν)| := abs_sub _ _
          _ = v ^ (1 - ν) + u ^ (1 - ν) := by
              rw [abs_of_pos hv_rpow_pos, abs_of_pos hu_rpow_pos]
      have h1 : |c ^ ν * f' c| * |v ^ (1 - ν) - u ^ (1 - ν)| ≤
          (|a| + 1) * (v ^ (1 - ν) + u ^ (1 - ν)) :=
        mul_le_mul hcb hsub_le (abs_nonneg _) (by positivity)
      have h2 : (|a| + 1) * (v ^ (1 - ν) + u ^ (1 - ν)) < ε * (ν - 1) := by
        have hsum : v ^ (1 - ν) + u ^ (1 - ν) < 2 * (ε * (ν - 1) / (2 * (|a| + 1))) := by linarith
        have ha1_pos : 0 < |a| + 1 := by positivity
        have := mul_lt_mul_of_pos_left hsum ha1_pos
        have hsimp : (|a| + 1) * (2 * (ε * (ν - 1) / (2 * (|a| + 1)))) = ε * (ν - 1) := by
          field_simp [ne_of_gt ha1_pos]
        linarith
      rw [div_lt_iff₀ (show 0 < -(1 - ν) by linarith)]
      linarith
    rw [Real.dist_eq]
    rcases lt_trichotomy t s with hts | rfl | hst
    · rw [abs_sub_comm]; exact hdiff_bound t s ht hts
    · simpa using hε
    · exact hdiff_bound s t hs hst
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  have hL' : Tendsto f atTop (𝓝 L) := hL
  refine ⟨L, hL', ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_pos : 0 < (ε / 2) * (ν - 1) := by
    have : 0 < ν - 1 := by linarith
    positivity
  obtain ⟨T1', hT1'⟩ := Metric.tendsto_atTop.mp hlim ((ε / 2) * (ν - 1)) hδ_pos
  refine ⟨max T0 T1', fun t ht => ?_⟩
  have ht0 : T0 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT0_pos ht0
  have ht_rpow_pos : 0 < t ^ (1 - ν) := Real.rpow_pos_of_pos ht_pos _
  have hbound_s : ∀ᶠ s in atTop,
      |f s - f t - a * (s ^ (1 - ν) - t ^ (1 - ν)) / (1 - ν)| ≤ (ε / 2) * t ^ (1 - ν) := by
    filter_upwards [Filter.Ioi_mem_atTop t] with s hs
    obtain ⟨c, hc, heq⟩ := hmvt t s ht0 hs
    have hc1 : T1' ≤ c := le_trans (le_max_right _ _) (le_trans ht (le_of_lt hc.1))
    have hc_close : |c ^ ν * f' c - a| < (ε / 2) * (ν - 1) := by
      simpa [Real.dist_eq] using hT1' c hc1
    have hrew : f s - f t - a * (s ^ (1 - ν) - t ^ (1 - ν)) / (1 - ν) =
        (c ^ ν * f' c - a) * (s ^ (1 - ν) - t ^ (1 - ν)) / (1 - ν) := by
      rw [heq]; ring
    rw [hrew, abs_div, abs_mul, abs_of_neg h1mν_neg]
    have hs_pos : 0 < s := lt_trans ht_pos hs
    have hs_rpow_pos : 0 < s ^ (1 - ν) := Real.rpow_pos_of_pos hs_pos _
    have hs_le_t : s ^ (1 - ν) ≤ t ^ (1 - ν) := by
      have h1 : t ^ (ν - 1) ≤ s ^ (ν - 1) :=
        Real.rpow_le_rpow (le_of_lt ht_pos) (le_of_lt hs) (by linarith)
      have htinv : t ^ (1 - ν) = (t ^ (ν - 1))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt ht_pos)]; congr 1; ring
      have hsinv : s ^ (1 - ν) = (s ^ (ν - 1))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hs_pos)]; congr 1; ring
      rw [htinv, hsinv]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) h1
    have habs_diff : |s ^ (1 - ν) - t ^ (1 - ν)| ≤ t ^ (1 - ν) := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [div_le_iff₀ (show 0 < -(1 - ν) by linarith)]
    have hmul := mul_le_mul (le_of_lt hc_close) habs_diff (abs_nonneg _) (le_of_lt hδ_pos)
    linarith
  have hlim_lhs : Tendsto (fun s => |f s - f t - a * (s ^ (1 - ν) - t ^ (1 - ν)) / (1 - ν)|)
      atTop (𝓝 |L - f t - a * (0 - t ^ (1 - ν)) / (1 - ν)|) := by
    refine Continuous.tendsto continuous_abs _ |>.comp ?_
    exact (hL'.sub tendsto_const_nhds).sub
      ((tendsto_const_nhds.mul (hrpow_zero.sub tendsto_const_nhds)).div_const _)
  have hlim_le : |L - f t - a * (0 - t ^ (1 - ν)) / (1 - ν)| ≤ (ε / 2) * t ^ (1 - ν) :=
    le_of_tendsto hlim_lhs hbound_s
  have hrew2 : L - f t - a * (0 - t ^ (1 - ν)) / (1 - ν) =
      -(f t - L - a / (1 - ν) * t ^ (1 - ν)) := by ring
  rw [hrew2, abs_neg] at hlim_le
  have hmul_pos : 0 < t ^ (ν - 1) := Real.rpow_pos_of_pos ht_pos _
  have hpow_cancel : t ^ (ν - 1) * t ^ (1 - ν) = 1 := by
    rw [← Real.rpow_add ht_pos, show ν - 1 + (1 - ν) = 0 by ring, Real.rpow_zero]
  rw [Real.dist_eq]
  have hrew3 : t ^ (ν - 1) * (f t - L) - a / (1 - ν) =
      t ^ (ν - 1) * (f t - L - a / (1 - ν) * t ^ (1 - ν)) := by
    calc t ^ (ν - 1) * (f t - L) - a / (1 - ν)
        = t ^ (ν - 1) * (f t - L) - a / (1 - ν) * (t ^ (ν - 1) * t ^ (1 - ν)) := by
          rw [hpow_cancel, mul_one]
      _ = t ^ (ν - 1) * (f t - L - a / (1 - ν) * t ^ (1 - ν)) := by ring
  rw [hrew3, abs_mul, abs_of_pos hmul_pos]
  have hle : t ^ (ν - 1) * |f t - L - a / (1 - ν) * t ^ (1 - ν)| ≤
      t ^ (ν - 1) * ((ε / 2) * t ^ (1 - ν)) :=
    mul_le_mul_of_nonneg_left hlim_le (le_of_lt hmul_pos)
  have hsimp : t ^ (ν - 1) * ((ε / 2) * t ^ (1 - ν)) = ε / 2 := by
    calc t ^ (ν - 1) * ((ε / 2) * t ^ (1 - ν))
        = (ε / 2) * (t ^ (ν - 1) * t ^ (1 - ν)) := by ring
      _ = ε / 2 := by rw [hpow_cancel, mul_one]
  linarith
