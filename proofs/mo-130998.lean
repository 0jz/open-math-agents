import OMAStatements.S_mo_130998

open Metric Set Filter Complex
open scoped Topology

private noncomputable def mobius (a w : ℂ) : ℂ :=
  (w - a) / (1 - star a * w)

private lemma mobius_denom_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 - star a * w ≠ 0 := by
  intro h
  have h1 : 1 = ‖star a * w‖ := by
    have : star a * w = 1 := sub_eq_zero.mp h |>.symm
    rw [this, norm_one]
  rw [norm_mul, norm_star] at h1
  have : ‖a‖ * ‖w‖ < 1 * 1 := by
    nlinarith [norm_nonneg a, norm_nonneg w]
  linarith

private lemma mobius_mapsTo {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    ‖mobius a w‖ < 1 := by
  unfold mobius
  have hd : 1 - star a * w ≠ 0 := mobius_denom_ne_zero ha hw
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hd)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [Complex.sq_norm, Complex.sq_norm]
  have hstar_re : (star a).re = a.re := rfl
  have hstar_im : (star a).im = -a.im := rfl
  have hdiff : Complex.normSq (1 - star a * w) - Complex.normSq (w - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, hstar_re, hstar_im]
    ring
  have ha2 : Complex.normSq a < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg a]
  have hw2 : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  linarith [mul_pos (sub_pos.mpr ha2) (sub_pos.mpr hw2)]

private lemma mobius_left_inv {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    mobius (-a) (mobius a w) = w := by
  have hd1 : 1 - star a * w ≠ 0 := mobius_denom_ne_zero ha hw
  have hna : ‖-a‖ < 1 := by simpa using ha
  have hm : ‖mobius a w‖ < 1 := mobius_mapsTo ha hw
  have hd2 : 1 - star (-a) * mobius a w ≠ 0 := mobius_denom_ne_zero hna hm
  have hden : 1 - star a * a ≠ 0 := mobius_denom_ne_zero ha ha
  have h1 : mobius a w = (w - a) / (1 - star a * w) := rfl
  have h2 : mobius (-a) (mobius a w) = (mobius a w + a) / (1 + star a * mobius a w) := by
    simp [mobius]
  rw [h2, h1, div_add' _ _ _ hd1, mul_div_assoc', one_add_div hd1, div_div_div_cancel_right₀ hd1]
  have hnum : w - a + a * (1 - star a * w) = w * (1 - star a * a) := by ring
  have hden' : 1 - star a * w + star a * (w - a) = 1 - star a * a := by ring
  rw [hnum, hden']
  exact mul_div_cancel_right₀ w hden

private lemma mobius_diffOn {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mobius a) (ball 0 1) := by
  unfold mobius
  refine (differentiableOn_id.sub (differentiableOn_const a)).div ?_ ?_
  · exact (differentiableOn_const 1).sub ((differentiableOn_const (star a)).mul differentiableOn_id)
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    exact mobius_denom_ne_zero ha hw

private lemma mobius_self {a : ℂ} : mobius a a = 0 := by
  simp [mobius]

private lemma mobius_neg_zero {a : ℂ} : mobius (-a) 0 = a := by
  simp [mobius]

private lemma schwarz_dslope_le_one {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg_maps : MapsTo g (ball 0 1) (ball 0 1)) (hg0 : g 0 = 0) :
    ∀ w ∈ ball (0 : ℂ) 1, ‖dslope g 0 w‖ ≤ 1 := by
  intro w hw
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz => (mem_ball_zero_iff.mp (hg_maps hz)).le
  have hle := Complex.norm_dslope_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) hg
    (fun z hz => by simpa [hg0, dist_zero_right] using (h1 z hz)) hw
  simpa using hle

private lemma max_mod_const_of_norm_eq_one {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh_le : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hnorm : ‖h w₀‖ = 1) :
    ∀ w ∈ ball (0 : ℂ) 1, h w = h w₀ := by
  have hmax : IsMaxOn (norm ∘ h) (ball (0 : ℂ) 1) w₀ := by
    intro w hw
    simp only [Function.comp_apply, hnorm]
    exact hh_le w hw
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hh hw₀ hmax

private lemma dslope_zero_of_ne {g : ℂ → ℂ} (hg0 : g 0 = 0) {x : ℂ} (hx : x ≠ 0) :
    dslope g 0 x = g x / x := by
  rw [dslope_of_ne _ hx, slope, sub_zero, hg0, vsub_eq_sub, sub_zero, smul_eq_mul, inv_mul_eq_div]

private lemma diffAt_zero_of_three_pt (F : ℂ → ℂ)
    (hF_maps : MapsTo F (ball 0 1) (ball 0 1)) (hF0 : F 0 = 0)
    (h3 : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
        MapsTo g (ball 0 1) (ball 0 1) ∧ g z = F z ∧ g u = F u ∧ g v = F v) :
    DifferentiableAt ℂ F 0 := by
  have hF_le : ∀ u ∈ ball (0 : ℂ) 1, ‖F u‖ ≤ ‖u‖ := by
    intro u hu
    obtain ⟨g, hg, hg_maps, hg0, hgu, _⟩ := h3 0 (mem_ball_self zero_lt_one) u hu u hu
    have hd := schwarz_dslope_le_one hg hg_maps (hg0.trans hF0) u hu
    by_cases hu0 : u = 0
    · simp [hu0, hF0]
    · rw [dslope_zero_of_ne (hg0.trans hF0) hu0, norm_div,
        div_le_one (norm_pos_iff.mpr hu0)] at hd
      rwa [← hgu]
  by_cases h_eq : ∃ u₀ ∈ ball (0 : ℂ) 1, u₀ ≠ 0 ∧ ‖F u₀‖ = ‖u₀‖
  · obtain ⟨u₀, hu₀, hu₀_ne, hnorm⟩ := h_eq
    have hF_lin : ∀ v ∈ ball (0 : ℂ) 1, F v = (F u₀ / u₀) * v := by
      intro v hv
      obtain ⟨g, hg, hg_maps, hg0, hgu₀, hgv⟩ := h3 0 (mem_ball_self zero_lt_one) u₀ hu₀ v hv
      let h := dslope g 0
      have hh : DifferentiableOn ℂ h (ball 0 1) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg
      have hh_le : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1 := schwarz_dslope_le_one hg hg_maps (hg0.trans hF0)
      have hhu₀ : h u₀ = F u₀ / u₀ := by
        simp only [h]
        rw [dslope_zero_of_ne (hg0.trans hF0) hu₀_ne, hgu₀]
      have hnorm_h : ‖h u₀‖ = 1 := by
        rw [hhu₀, norm_div, hnorm]
        exact div_self (norm_ne_zero_iff.mpr hu₀_ne)
      have hconst := max_mod_const_of_norm_eq_one hh hh_le hu₀ hnorm_h v hv
      rw [hhu₀] at hconst
      have hgv_eq : g v = v * h v := by
        have := sub_smul_dslope g 0 v
        simp only [sub_zero, smul_eq_mul, hg0, hF0] at this
        exact this.symm
      rw [← hgv, hgv_eq, hconst]
      ring
    have h_ev : F =ᶠ[𝓝 0] fun v => (F u₀ / u₀) * v :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hF_lin
    exact ((differentiableAt_const (F u₀ / u₀)).mul differentiableAt_id).congr_of_eventuallyEq h_ev
  · push_neg at h_eq
    have hF_lt : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → ‖F u‖ < ‖u‖ := fun u hu hne =>
      lt_of_le_of_ne (hF_le u hu) (h_eq u hu hne)
    let q : ℂ → ℂ := fun u => F u / u
    have h_lip : ∀ u ∈ ball (0 : ℂ) (1 / 2), u ≠ 0 → ∀ v ∈ ball (0 : ℂ) (1 / 2), v ≠ 0 →
        ‖q v - q u‖ ≤ (8 / 3 : ℝ) * ‖v - u‖ := by
      intro u hu hu0 v hv hv0
      have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hu
      have hv1 : v ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hv
      obtain ⟨g, hg, hg_maps, hg0, hgu, hgv⟩ := h3 0 (mem_ball_self zero_lt_one) u hu1 v hv1
      let h := dslope g 0
      have hh : DifferentiableOn ℂ h (ball 0 1) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg
      have hh_le : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1 := schwarz_dslope_le_one hg hg_maps (hg0.trans hF0)
      have hhu_eq : h u = q u := by
        simp only [h, q]
        rw [dslope_zero_of_ne (hg0.trans hF0) hu0, hgu]
      have hhv_eq : h v = q v := by
        simp only [h, q]
        rw [dslope_zero_of_ne (hg0.trans hF0) hv0, hgv]
      have hhu_lt : ‖h u‖ < 1 := by
        rw [hhu_eq]
        simp only [q, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr hu0)).mpr (hF_lt u hu1 hu0)
      have hh_maps : MapsTo h (ball 0 1) (ball 0 1) := by
        intro w hw
        rw [mem_ball_zero_iff]
        by_contra hnot
        have hw1 : ‖h w‖ = 1 := le_antisymm (hh_le w hw) (not_lt.mp hnot)
        have hconst := max_mod_const_of_norm_eq_one hh hh_le hw hw1 u hu1
        linarith [hconst ▸ hw1]
      have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu1
      have hnu_norm : ‖-u‖ < 1 := by simpa using hu_norm
      have hhu_norm : ‖h u‖ < 1 := hhu_lt
      let k : ℂ → ℂ := fun w => mobius (h u) (h (mobius (-u) w))
      have hk_diff : DifferentiableOn ℂ k (ball 0 1) := by
        refine (mobius_diffOn hhu_norm).comp ?_ ?_
        · refine hh.comp (mobius_diffOn hnu_norm) ?_
          intro w hw
          rw [mem_ball_zero_iff] at hw ⊢
          exact mobius_mapsTo hnu_norm hw
        · intro w hw
          rw [mem_ball_zero_iff] at hw
          exact hh_maps (mem_ball_zero_iff.mpr (mobius_mapsTo hnu_norm hw))
      have hk_maps : MapsTo k (ball 0 1) (ball 0 1) := by
        intro w hw
        rw [mem_ball_zero_iff] at hw ⊢
        exact mobius_mapsTo hhu_norm (mem_ball_zero_iff.mp (hh_maps (mem_ball_zero_iff.mpr (mobius_mapsTo hnu_norm hw))))
      have hk0 : k 0 = 0 := by
        simp [k, mobius_neg_zero, mobius_self]
      let w₀ := mobius u v
      have hw₀ : w₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mobius_mapsTo hu_norm (mem_ball_zero_iff.mp hv1))
      have hkw₀ : k w₀ = mobius (h u) (h v) := by
        simp [k, w₀, mobius_left_inv hu_norm (mem_ball_zero_iff.mp hv1)]
      have h_schwarz := schwarz_dslope_le_one hk_diff hk_maps hk0 w₀ hw₀
      have hk_bound : ‖mobius (h u) (h v)‖ ≤ ‖mobius u v‖ := by
        rw [← hkw₀]
        by_cases hw0 : w₀ = 0
        · simp [hw0, hk0]
        · rw [dslope_zero_of_ne hk0 hw0, norm_div,
            div_le_one (norm_pos_iff.mpr hw0)] at h_schwarz
          exact h_schwarz
      rw [hhu_eq, hhv_eq] at hk_bound
      have hqv_lt : ‖q v‖ < 1 := by
        rw [← hhv_eq]
        exact mem_ball_zero_iff.mp (hh_maps hv1)
      have hqu_lt : ‖q u‖ < 1 := by
        rw [← hhu_eq]
        exact hhu_lt
      have hden1 : ‖1 - star (q u) * q v‖ ≤ 2 := by
        calc ‖1 - star (q u) * q v‖
            ≤ ‖(1 : ℂ)‖ + ‖star (q u) * q v‖ := norm_sub_le _ _
          _ = 1 + ‖q u‖ * ‖q v‖ := by simp [norm_mul, Complex.norm_conj]
          _ ≤ 1 + 1 * 1 := by nlinarith [norm_nonneg (q u), norm_nonneg (q v)]
          _ = 2 := by norm_num
      have hden1_pos : 0 < ‖1 - star (q u) * q v‖ :=
        norm_pos_iff.mpr (mobius_denom_ne_zero hqu_lt hqv_lt)
      have hu_half : ‖u‖ < 1 / 2 := mem_ball_zero_iff.mp hu
      have hv_half : ‖v‖ < 1 / 2 := mem_ball_zero_iff.mp hv
      have hden2 : (3 / 4 : ℝ) ≤ ‖1 - star u * v‖ := by
        have hsub := norm_sub_norm_le (1 : ℂ) (star u * v)
        simp only [norm_one, norm_mul, norm_star] at hsub
        have huv : ‖u‖ * ‖v‖ < 1 / 4 := by nlinarith [norm_nonneg u, norm_nonneg v]
        linarith
      have hden2_pos : 0 < ‖1 - star u * v‖ := by linarith
      unfold mobius at hk_bound
      rw [norm_div, norm_div] at hk_bound
      calc ‖q v - q u‖
          = (‖q v - q u‖ / ‖1 - star (q u) * q v‖) * ‖1 - star (q u) * q v‖ := by
              rw [div_mul_cancel₀ _ hden1_pos.ne']
        _ ≤ (‖v - u‖ / ‖1 - star u * v‖) * 2 :=
            mul_le_mul hk_bound hden1 hden1_pos.le (div_nonneg (norm_nonneg _) hden2_pos.le)
        _ ≤ (‖v - u‖ / (3 / 4)) * 2 := by
            gcongr
        _ = (8 / 3 : ℝ) * ‖v - u‖ := by ring
    have hcauchy : Cauchy (Filter.map q (𝓝[≠] (0 : ℂ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      let δ : ℝ := min (1 / 2) (3 * ε / 16)
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      refine ⟨q '' (ball (0 : ℂ) δ \ {0}), ?_, ?_⟩
      · refine Filter.mem_map.mpr ?_
        refine mem_nhdsWithin.mpr ⟨ball (0 : ℂ) δ, isOpen_ball, mem_ball_self hδ, ?_⟩
        intro z hz
        exact ⟨z, hz, rfl⟩
      · rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩ _ ⟨v, ⟨hv, hv0⟩, rfl⟩
        rw [dist_eq_norm]
        have hu_half : u ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball (min_le_left _ _) hu
        have hv_half : v ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball (min_le_left _ _) hv
        have h_est := h_lip u hu_half hu0 v hv_half hv0
        have huδ : ‖u‖ < 3 * ε / 16 := lt_of_lt_of_le (mem_ball_zero_iff.mp hu) (min_le_right _ _)
        have hvδ : ‖v‖ < 3 * ε / 16 := lt_of_lt_of_le (mem_ball_zero_iff.mp hv) (min_le_right _ _)
        have hvu : ‖v - u‖ < 3 * ε / 8 := by
          calc ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le _ _
            _ < 3 * ε / 16 + 3 * ε / 16 := add_lt_add hvδ huδ
            _ = 3 * ε / 8 := by ring
        calc ‖q u - q v‖ = ‖q v - q u‖ := norm_sub_rev _ _
          _ ≤ (8 / 3 : ℝ) * ‖v - u‖ := h_est
          _ < (8 / 3 : ℝ) * (3 * ε / 8) := mul_lt_mul_of_pos_left hvu (by norm_num)
          _ = ε := by ring
    obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
    have hL' : Tendsto q (𝓝[≠] (0 : ℂ)) (𝓝 L) := hL
    have h_deriv : HasDerivAt F L 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine hL'.congr' ?_
      refine Filter.eventually_iff_exists_mem.mpr ⟨{0}ᶜ, self_mem_nhdsWithin, fun u _ => ?_⟩
      simp only [q, slope, sub_zero, hF0, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div]
    exact h_deriv.differentiableAt

theorem OMA.solution : type_of% @OMA.S_mo_130998.main := by
  intro F hF_maps h3 z₀ hz₀
  have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have ha_norm : ‖F z₀‖ < 1 := mem_ball_zero_iff.mp (hF_maps hz₀)
  let a := F z₀
  let Ftilde : ℂ → ℂ := fun w => mobius a (F (mobius (-z₀) w))
  have hnz₀_norm : ‖-z₀‖ < 1 := by simpa using hz₀_norm
  have hFt_maps : MapsTo Ftilde (ball 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    exact mobius_mapsTo ha_norm (mem_ball_zero_iff.mp (hF_maps (mem_ball_zero_iff.mpr (mobius_mapsTo hnz₀_norm hw))))
  have hFt0 : Ftilde 0 = 0 := by
    simp [Ftilde, a, mobius_neg_zero, mobius_self]
  have hFt3 : ∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
        MapsTo g (ball 0 1) (ball 0 1) ∧ g z = Ftilde z ∧ g u = Ftilde u ∧ g v = Ftilde v := by
    intro z hz u hu v hv
    have hz' : mobius (-z₀) z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mobius_mapsTo hnz₀_norm (mem_ball_zero_iff.mp hz))
    have hu' : mobius (-z₀) u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mobius_mapsTo hnz₀_norm (mem_ball_zero_iff.mp hu))
    have hv' : mobius (-z₀) v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mobius_mapsTo hnz₀_norm (mem_ball_zero_iff.mp hv))
    obtain ⟨g, hg_diff, hg_maps, hgz, hgu, hgv⟩ := h3 _ hz' _ hu' _ hv'
    refine ⟨fun w => mobius a (g (mobius (-z₀) w)), ?_, ?_, ?_, ?_, ?_⟩
    · refine (mobius_diffOn ha_norm).comp ?_ ?_
      · refine hg_diff.comp (mobius_diffOn hnz₀_norm) ?_
        intro w hw
        exact mem_ball_zero_iff.mpr (mobius_mapsTo hnz₀_norm (mem_ball_zero_iff.mp hw))
      · intro w hw
        exact hg_maps (mem_ball_zero_iff.mpr (mobius_mapsTo hnz₀_norm (mem_ball_zero_iff.mp hw)))
    · intro w hw
      exact mem_ball_zero_iff.mpr (mobius_mapsTo ha_norm (mem_ball_zero_iff.mp (hg_maps (mem_ball_zero_iff.mpr (mobius_mapsTo hnz₀_norm (mem_ball_zero_iff.mp hw))))))
    · simp [Ftilde, hgz]
    · simp [Ftilde, hgu]
    · simp [Ftilde, hgv]
  have hFt_diff : DifferentiableAt ℂ Ftilde 0 := diffAt_zero_of_three_pt Ftilde hFt_maps hFt0 hFt3
  have hna_norm : ‖-a‖ < 1 := by simpa using ha_norm
  have hF_eq : F =ᶠ[𝓝 z₀] fun z => mobius (-a) (Ftilde (mobius z₀ z)) := by
    refine Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀) fun z hz => ?_
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 : mobius (-z₀) (mobius z₀ z) = z := mobius_left_inv hz₀_norm hz_norm
    have hFz_norm : ‖F z‖ < 1 := mem_ball_zero_iff.mp (hF_maps hz)
    have h2 : mobius (-a) (mobius a (F z)) = F z := mobius_left_inv ha_norm hFz_norm
    simp only [Ftilde, h1, h2]
  have hm1 : DifferentiableAt ℂ (mobius z₀) z₀ :=
    (mobius_diffOn hz₀_norm).differentiableAt (isOpen_ball.mem_nhds hz₀)
  have hm2 : DifferentiableAt ℂ (mobius (-a)) (Ftilde (mobius z₀ z₀)) := by
    rw [mobius_self, hFt0]
    exact (mobius_diffOn hna_norm).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hcomp : DifferentiableAt ℂ (fun z => mobius (-a) (Ftilde (mobius z₀ z))) z₀ :=
    hm2.comp (f := fun z => Ftilde (mobius z₀ z)) z₀
      ((by rwa [mobius_self] : DifferentiableAt ℂ Ftilde (mobius z₀ z₀)).comp z₀ hm1)
  exact (hcomp.congr_of_eventuallyEq hF_eq).differentiableWithinAt
