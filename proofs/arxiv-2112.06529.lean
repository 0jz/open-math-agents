import OMAStatements.S_arxiv_2112_06529
import Mathlib

namespace OMA.S_arxiv_2112_06529

open Filter Topology

private lemma aux_pos {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < a * (1 - s ^ b) - b * s ^ (b - a) * (1 - s ^ a) := by
  let φ : ℝ → ℝ := fun t => a - b * t ^ (b - a) + (b - a) * t ^ b
  have hφ_eq : ∀ t > 0, a * (1 - t ^ b) - b * t ^ (b - a) * (1 - t ^ a) = φ t := by
    intro t ht
    have hpow : t ^ (b - a) * t ^ a = t ^ b := by
      rw [← Real.rpow_add ht]; congr 1; ring
    dsimp [φ]
    calc a * (1 - t ^ b) - b * t ^ (b - a) * (1 - t ^ a)
        = a - a * t ^ b - b * t ^ (b - a) + b * (t ^ (b - a) * t ^ a) := by ring
      _ = a - a * t ^ b - b * t ^ (b - a) + b * t ^ b := by rw [hpow]
      _ = a - b * t ^ (b - a) + (b - a) * t ^ b := by ring
  rw [hφ_eq s hs0]
  have hba : 0 < b - a := sub_pos.2 hab
  have hb : 0 < b := lt_trans ha hab
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (b * (b - a) * t ^ (b - a - 1) * (t ^ a - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => b * x ^ (b - a)) (b * ((b - a) * t ^ (b - a - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := b - a) (Or.inl ht.1.ne')).const_mul b
    have h2 : HasDerivAt (fun x => (b - a) * x ^ b) ((b - a) * (b * t ^ (b - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := b) (Or.inl ht.1.ne')).const_mul (b - a)
    have h3 : HasDerivAt φ (0 - b * ((b - a) * t ^ (b - a - 1)) + (b - a) * (b * t ^ (b - 1))) t :=
      ((hasDerivAt_const t a).sub h1).add h2
    refine h3.congr_deriv ?_
    have hpow : t ^ (b - a - 1) * t ^ a = t ^ (b - 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    calc 0 - b * ((b - a) * t ^ (b - a - 1)) + (b - a) * (b * t ^ (b - 1))
        = b * (b - a) * (t ^ (b - 1) - t ^ (b - a - 1)) := by ring
      _ = b * (b - a) * (t ^ (b - a - 1) * t ^ a - t ^ (b - a - 1)) := by rw [hpow]
      _ = b * (b - a) * t ^ (b - a - 1) * (t ^ a - 1) := by ring
  have hφ_cont : ContinuousOn φ (Set.Ioc 0 1) := by
    intro t ht
    have h1 : ContinuousAt (fun x : ℝ => x ^ (b - a)) t :=
      Real.continuousAt_rpow_const t (b - a) (Or.inl ht.1.ne')
    have h2 : ContinuousAt (fun x : ℝ => x ^ b) t :=
      Real.continuousAt_rpow_const t b (Or.inl ht.1.ne')
    exact ((continuousAt_const.sub (continuousAt_const.mul h1)).add
      (continuousAt_const.mul h2)).continuousWithinAt
  have hanti : StrictAntiOn φ (Set.Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hφ_cont
    intro t ht
    rw [interior_Ioc] at ht
    rw [(hφ_deriv t ht).deriv]
    have hta : t ^ a < 1 := Real.rpow_lt_one ht.1.le ht.2 ha
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hb hba) (Real.rpow_pos_of_pos ht.1 _)) (sub_neg.2 hta)
  have hφ1 : φ 1 = 0 := by simp [φ]
  rw [← hφ1]
  exact hanti ⟨hs0, hs1.le⟩ ⟨zero_lt_one, le_rfl⟩ hs1

private lemma main_proof (p q : ℝ) (hp : 1 < p) (hpq : p < q) :
    StrictMonoOn (h p q) (Set.Ioo 0 1) ∧
      Set.BijOn (h p q) (Set.Ioo 0 1) (Set.Ioo 1 ((q - 1) / (p - 1))) := by
  set a := p - 1
  set b := q - 1
  have ha : 0 < a := sub_pos.2 hp
  have hab : a < b := sub_lt_sub_right hpq 1
  have hb : 0 < b := lt_trans ha hab
  have hden_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 - s ^ a := fun s hs =>
    sub_pos.2 (Real.rpow_lt_one hs.1.le hs.2 ha)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (h p q)
        ((a * s ^ (a - 1) * (1 - s ^ b) - b * s ^ (b - 1) * (1 - s ^ a)) / (1 - s ^ a) ^ 2) s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ b) (-(b * s ^ (b - 1))) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub
        (Real.hasDerivAt_rpow_const (p := b) (Or.inl hs.1.ne'))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ a) (-(a * s ^ (a - 1))) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub
        (Real.hasDerivAt_rpow_const (p := a) (Or.inl hs.1.ne'))).congr_deriv (by ring)
    have hq := h1.div h2 (hden_pos s hs).ne'
    refine hq.congr_deriv ?_
    ring
  have hcont : ContinuousOn (h p q) (Set.Ioo 0 1) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (h p q) (Set.Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont
    intro s hs
    rw [interior_Ioo] at hs
    rw [(hderiv s hs).deriv]
    apply div_pos _ (sq_pos_of_pos (hden_pos s hs))
    have hpow : s ^ (b - 1) = s ^ (a - 1) * s ^ (b - a) := by
      rw [← Real.rpow_add hs.1]; congr 1; ring
    have hfac : a * s ^ (a - 1) * (1 - s ^ b) - b * s ^ (b - 1) * (1 - s ^ a) =
        s ^ (a - 1) * (a * (1 - s ^ b) - b * s ^ (b - a) * (1 - s ^ a)) := by
      rw [hpow]; ring
    rw [hfac]
    exact mul_pos (Real.rpow_pos_of_pos hs.1 _) (aux_pos ha hab hs.1 hs.2)
  have hlim0 : Tendsto (h p q) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => 1 - s ^ b) (𝓝[>] 0) (𝓝 1) := by
      have hb0 : Tendsto (fun s : ℝ => s ^ b) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_rpow_const hb.le).tendsto (0 : ℝ)
        rw [Real.zero_rpow hb.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.sub hb0
    have h2 : Tendsto (fun s : ℝ => 1 - s ^ a) (𝓝[>] 0) (𝓝 1) := by
      have ha0 : Tendsto (fun s : ℝ => s ^ a) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_rpow_const ha.le).tendsto (0 : ℝ)
        rw [Real.zero_rpow ha.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.sub ha0
    have hdiv := h1.div h2 one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hlim1 : Tendsto (h p q) (𝓝[<] 1) (𝓝 (b / a)) := by
    have hb_d : HasDerivAt (fun x : ℝ => x ^ b) b 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := b) (Or.inl one_ne_zero)
    have ha_d : HasDerivAt (fun x : ℝ => x ^ a) a 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := a) (Or.inl one_ne_zero)
    have hslope_b : Tendsto (fun s : ℝ => (1 - s ^ b) / (1 - s)) (𝓝[<] 1) (𝓝 b) := by
      have hs := (hasDerivAt_iff_tendsto_slope.1 hb_d).mono_left
        (nhdsWithin_mono 1 (fun x (hx : x < 1) => hx.ne))
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs1 : s < 1)
      simp only [slope_def_field, Real.one_rpow]
      have hne : s - 1 ≠ 0 := sub_ne_zero.2 hs1.ne
      have hne' : 1 - s ≠ 0 := sub_ne_zero.2 hs1.ne'
      rw [div_eq_div_iff hne hne']; ring
    have hslope_a : Tendsto (fun s : ℝ => (1 - s ^ a) / (1 - s)) (𝓝[<] 1) (𝓝 a) := by
      have hs := (hasDerivAt_iff_tendsto_slope.1 ha_d).mono_left
        (nhdsWithin_mono 1 (fun x (hx : x < 1) => hx.ne))
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs1 : s < 1)
      simp only [slope_def_field, Real.one_rpow]
      have hne : s - 1 ≠ 0 := sub_ne_zero.2 hs1.ne
      have hne' : 1 - s ≠ 0 := sub_ne_zero.2 hs1.ne'
      rw [div_eq_div_iff hne hne']; ring
    have hdiv := hslope_b.div hslope_a ha.ne'
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs1 : s < 1)
    have hne : 1 - s ≠ 0 := sub_ne_zero.2 hs1.ne'
    simp only [h, a, b, Pi.div_apply]
    rw [div_div_div_cancel_right₀ hne]
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro s hs
    have hgt1 : 1 < h p q s := by
      have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), h p q t ≤ h p q (s / 2) := by
        have hlt2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < s / 2 :=
          nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hs.1))
        filter_upwards [self_mem_nhdsWithin, hlt2] with t (ht0 : 0 < t) ht2
        exact (hmono ⟨ht0, by linarith [hs.2]⟩ ⟨half_pos hs.1, by linarith [hs.2]⟩ ht2).le
      have h1le : 1 ≤ h p q (s / 2) := le_of_tendsto hlim0 hle
      have hstrict : h p q (s / 2) < h p q s :=
        hmono ⟨half_pos hs.1, by linarith [hs.2]⟩ hs (half_lt_self hs.1)
      linarith
    have hltba : h p q s < b / a := by
      set m := (s + 1) / 2 with hm_def
      have hm : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1, hm_def], by linarith [hs.2, hm_def]⟩
      have hge : ∀ᶠ t in 𝓝[<] (1 : ℝ), h p q m ≤ h p q t := by
        have hgt : ∀ᶠ t in 𝓝[<] (1 : ℝ), m < t := nhdsWithin_le_nhds (Ioi_mem_nhds hm.2)
        filter_upwards [self_mem_nhdsWithin, hgt] with t (ht1 : t < 1) hmt
        exact (hmono hm ⟨lt_trans hm.1 hmt, ht1⟩ hmt).le
      have hle_lim : h p q m ≤ b / a := ge_of_tendsto hlim1 hge
      have hstrict : h p q s < h p q m := hmono hs hm (by linarith [hs.2, hm_def])
      linarith
    exact ⟨hgt1, hltba⟩
  · intro y hy
    have hev0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), h p q s < y ∧ s < 1 :=
      (hlim0.eventually (Iio_mem_nhds hy.1)).and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    obtain ⟨s1, ⟨hs1_lt, hs1_1⟩, hs1_pos⟩ := (hev0.and self_mem_nhdsWithin).exists
    have hs1_pos' : 0 < s1 := hs1_pos
    have hev1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), y < h p q s ∧ s1 < s :=
      (hlim1.eventually (Ioi_mem_nhds hy.2)).and (nhdsWithin_le_nhds (Ioi_mem_nhds hs1_1))
    obtain ⟨s2, ⟨hs2_gt, hs12⟩, hs2_1⟩ := (hev1.and self_mem_nhdsWithin).exists
    have hs2_1' : s2 < 1 := hs2_1
    have hsub : Set.Icc s1 s2 ⊆ Set.Ioo 0 1 := fun s hs =>
      ⟨lt_of_lt_of_le hs1_pos' hs.1, lt_of_le_of_lt hs.2 hs2_1'⟩
    obtain ⟨s, hs_mem, hsy⟩ := intermediate_value_Icc hs12.le (hcont.mono hsub) ⟨hs1_lt.le, hs2_gt.le⟩
    exact ⟨s, hsub hs_mem, hsy⟩

end OMA.S_arxiv_2112_06529

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_06529.main := OMA.S_arxiv_2112_06529.main_proof
