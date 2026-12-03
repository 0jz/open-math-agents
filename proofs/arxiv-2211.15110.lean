import OMAStatements.S_arxiv_2211_15110

open OMA.S_arxiv_2211_15110

private lemma pi_div_two_mul_cot_ge (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 - t ^ 2 ≤ Real.pi / 2 * t * (1 / Real.tan (Real.pi / 2 * t)) := by
  rcases eq_or_lt_of_le ht1 with rfl | htlt
  · simp [Real.tan_pi_div_two]
  set u : ℝ := Real.pi / 2 * t
  have hu0 : 0 < u := mul_pos (half_pos Real.pi_pos) ht0
  have hupi : u < Real.pi / 2 := by
    have := mul_lt_mul_of_pos_left htlt (half_pos Real.pi_pos)
    simpa [u] using this
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
  have hpi2_gt8 : (8 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hcoef_pos : 0 < 1 - 8 / Real.pi ^ 2 := by
    rw [sub_pos, div_lt_one hpi2_pos]
    exact hpi2_gt8
  let f : ℝ → ℝ := fun x => x * Real.cos x - (1 - 4 * x ^ 2 / Real.pi ^ 2) * Real.sin x
  let q : ℝ → ℝ := fun x => 4 / Real.pi ^ 2 * x - (1 - 8 / Real.pi ^ 2) * Real.tan x
  have hcos_pos : ∀ x ∈ Set.Ico (0 : ℝ) (Real.pi / 2), 0 < Real.cos x := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt f (x * Real.cos x * q x) x := by
    intro x hx
    have hcos_ne : Real.cos x ≠ 0 := (hcos_pos x ⟨hx.1.le, hx.2⟩).ne'
    have h1 : HasDerivAt (fun y => y * Real.cos y) (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    have hpoly : HasDerivAt (fun y => 1 - 4 * y ^ 2 / Real.pi ^ 2)
        (-(4 * (2 * x) / Real.pi ^ 2)) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul 4).div_const (Real.pi ^ 2)
      have hv : 4 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) / Real.pi ^ 2 = 4 * (2 * x) / Real.pi ^ 2 := by
        norm_num
      have hp' : HasDerivAt (fun y => 4 * y ^ 2 / Real.pi ^ 2) (4 * (2 * x) / Real.pi ^ 2) x := by
        rwa [hv] at hp
      exact hp'.const_sub 1
    have h2 : HasDerivAt (fun y => (1 - 4 * y ^ 2 / Real.pi ^ 2) * Real.sin y)
        (-(4 * (2 * x) / Real.pi ^ 2) * Real.sin x +
          (1 - 4 * x ^ 2 / Real.pi ^ 2) * Real.cos x) x :=
      hpoly.mul (Real.hasDerivAt_sin x)
    have hsub := h1.sub h2
    have hqeq : 1 * Real.cos x + x * -Real.sin x -
        (-(4 * (2 * x) / Real.pi ^ 2) * Real.sin x + (1 - 4 * x ^ 2 / Real.pi ^ 2) * Real.cos x) =
        x * Real.cos x * q x := by
      dsimp only [q]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_ne]
      ring
    rwa [hqeq] at hsub
  have hq_deriv : ∀ x ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      HasDerivAt q (4 / Real.pi ^ 2 - (1 - 8 / Real.pi ^ 2) / Real.cos x ^ 2) x := by
    intro x hx
    have hcos_ne : Real.cos x ≠ 0 := (hcos_pos x hx).ne'
    have h1 : HasDerivAt (fun y => 4 / Real.pi ^ 2 * y) (4 / Real.pi ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (4 / Real.pi ^ 2)
    have h2 : HasDerivAt (fun y => (1 - 8 / Real.pi ^ 2) * Real.tan y)
        ((1 - 8 / Real.pi ^ 2) / Real.cos x ^ 2) x := by
      have ht := (Real.hasDerivAt_tan hcos_ne).const_mul (1 - 8 / Real.pi ^ 2)
      have hv : (1 - 8 / Real.pi ^ 2) * (1 / Real.cos x ^ 2) =
          (1 - 8 / Real.pi ^ 2) / Real.cos x ^ 2 := by ring
      rwa [hv] at ht
    exact h1.sub h2
  have hf_cont : Continuous f := by
    dsimp only [f]
    continuity
  have hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ f x := by
    by_contra hneg
    push_neg at hneg
    obtain ⟨x_bad, hx_bad, hfx_bad⟩ := hneg
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨x_bad, hx_bad⟩ hf_cont.continuousOn
    have hfu₀_neg : f u₀ < 0 := lt_of_le_of_lt (hu₀_min hx_bad) hfx_bad
    have hf0 : f 0 = 0 := by simp [f]
    have hfpi : f (Real.pi / 2) = 0 := by
      dsimp only [f]
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      field_simp [Real.pi_ne_zero]
      ring
    have hu₀_pos : 0 < u₀ := by
      rcases eq_or_lt_of_le hu₀_mem.1 with h0 | hpos
      · rw [← h0, hf0] at hfu₀_neg; linarith
      · exact hpos
    have hu₀_lt : u₀ < Real.pi / 2 := by
      rcases eq_or_lt_of_le hu₀_mem.2 with h1 | hlt
      · rw [h1, hfpi] at hfu₀_neg; linarith
      · exact hlt
    have hlocmin : IsLocalMin f u₀ :=
      hu₀_min.isLocalMin (Icc_mem_nhds hu₀_pos hu₀_lt)
    have hderiv0 : u₀ * Real.cos u₀ * q u₀ = 0 :=
      hlocmin.hasDerivAt_eq_zero (hf_deriv u₀ ⟨hu₀_pos, hu₀_lt⟩)
    have hqu₀ : q u₀ = 0 := by
      have hpos : u₀ * Real.cos u₀ ≠ 0 :=
        mul_ne_zero hu₀_pos.ne' (hcos_pos u₀ ⟨hu₀_pos.le, hu₀_lt⟩).ne'
      exact (mul_eq_zero.mp hderiv0).resolve_left hpos
    have hq_cont_on : ∀ a b : ℝ, 0 ≤ a → b ≤ u₀ → ContinuousOn q (Set.Icc a b) := by
      intro a b ha hb x hx
      exact (hq_deriv x ⟨ha.trans hx.1, lt_of_le_of_lt (hx.2.trans hb) hu₀_lt⟩).continuousAt.continuousWithinAt
    have hq_pos_mid : ∀ x ∈ Set.Ioo (0 : ℝ) u₀, 0 < q x := by
      intro x hx
      by_contra hle
      push_neg at hle
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope q
        (fun y => 4 / Real.pi ^ 2 - (1 - 8 / Real.pi ^ 2) / Real.cos y ^ 2) hx.1
        (hq_cont_on 0 x le_rfl hx.2.le)
        (fun y hy => hq_deriv y ⟨hy.1.le, lt_trans (lt_trans hy.2 hx.2) hu₀_lt⟩)
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope q
        (fun y => 4 / Real.pi ^ 2 - (1 - 8 / Real.pi ^ 2) / Real.cos y ^ 2) hx.2
        (hq_cont_on x u₀ hx.1.le le_rfl)
        (fun y hy => hq_deriv y ⟨(hx.1.trans hy.1).le, lt_trans hy.2 hu₀_lt⟩)
      have hq0 : q 0 = 0 := by simp [q]
      have hd₁_le : 4 / Real.pi ^ 2 - (1 - 8 / Real.pi ^ 2) / Real.cos c₁ ^ 2 ≤ 0 := by
        rw [hslope₁, hq0, sub_zero, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg hle hx.1.le
      have hd₂_ge : 0 ≤ 4 / Real.pi ^ 2 - (1 - 8 / Real.pi ^ 2) / Real.cos c₂ ^ 2 := by
        rw [hslope₂, hqu₀, zero_sub]
        exact div_nonneg (by linarith) (sub_nonneg.mpr hx.2.le)
      have hc₁_lt_c₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
      have hcos_lt : Real.cos c₂ < Real.cos c₁ :=
        Real.strictAntiOn_cos ⟨hc₁.1.le, (lt_trans hc₁.2 (lt_trans hx.2 hu₀_lt)).le.trans (by linarith)⟩
          ⟨(lt_trans hx.1 hc₂.1).le, (lt_trans hc₂.2 hu₀_lt).le.trans (by linarith)⟩ hc₁_lt_c₂
      have hcos2_pos : 0 < Real.cos c₂ := hcos_pos c₂ ⟨(lt_trans hx.1 hc₂.1).le, lt_trans hc₂.2 hu₀_lt⟩
      have hcos1_pos : 0 < Real.cos c₁ := hcos_pos c₁ ⟨hc₁.1.le, lt_trans hc₁.2 (lt_trans hx.2 hu₀_lt)⟩
      have hsq_lt : Real.cos c₂ ^ 2 < Real.cos c₁ ^ 2 := by nlinarith
      have hdiv_lt : (1 - 8 / Real.pi ^ 2) / Real.cos c₁ ^ 2 <
          (1 - 8 / Real.pi ^ 2) / Real.cos c₂ ^ 2 :=
        div_lt_div_of_pos_left hcoef_pos (sq_pos_of_pos hcos2_pos) hsq_lt
      linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
      (fun y => y * Real.cos y * q y) hu₀_pos hf_cont.continuousOn
      (fun y hy => hf_deriv y ⟨hy.1, lt_trans hy.2 hu₀_lt⟩)
    have hc_pos_deriv : 0 < c * Real.cos c * q c :=
      mul_pos (mul_pos hc.1 (hcos_pos c ⟨hc.1.le, lt_trans hc.2 hu₀_lt⟩)) (hq_pos_mid c hc)
    rw [hslope, hf0, sub_zero, sub_zero] at hc_pos_deriv
    have hfu₀_pos : 0 < f u₀ := (div_pos_iff_of_pos_right hu₀_pos).mp hc_pos_deriv
    linarith
  have hfu := hf_nonneg u ⟨hu0.le, hupi.le⟩
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hcos_u : 0 < Real.cos u := hcos_pos u ⟨hu0.le, hupi⟩
  have htan_eq : 1 / Real.tan u = Real.cos u / Real.sin u := by
    rw [Real.tan_eq_sin_div_cos, one_div_div]
  have ht_eq : 4 * u ^ 2 / Real.pi ^ 2 = t ^ 2 := by
    dsimp only [u]
    field_simp [Real.pi_ne_zero]
    ring
  rw [htan_eq]
  rw [← mul_div_assoc, le_div_iff₀ hsin_pos]
  dsimp only [f] at hfu
  rw [ht_eq] at hfu
  linarith

private lemma sigma_n_eq_prod {n : ℕ} (a : Fin n → ℝ) :
    sigma a n = ∏ i : Fin n, a i := by
  unfold sigma
  have hcard : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    simpa [Fintype.card_fin] using Finset.card_eq_iff_eq_univ s
  rw [hcard, Finset.sum_singleton]

private lemma sigma_pred_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    sigma a (n - 1) = sigma a n * ∑ i : Fin n, (a i)⁻¹ := by
  rw [sigma_n_eq_prod, Finset.mul_sum]
  unfold sigma
  refine Finset.sum_nbij'
    (fun s : Finset (Fin n) =>
      if h : (Finset.univ \ s).Nonempty then h.choose else ⟨0, by omega⟩)
    (fun i : Fin n => Finset.univ.erase i)
    (fun _ _ => Finset.mem_univ _)
    (fun i _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩)
    (fun s hs => ?_) (fun i _ => ?_) (fun s hs => ?_)
  · have hscard : s.card = n - 1 := (Finset.mem_powersetCard.mp hs).2
    have hdiff_card : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hscard]
      omega
    have hne : (Finset.univ \ s).Nonempty := Finset.card_pos.mp (by omega)
    simp only [dif_pos hne]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff_card
    have hch : hne.choose = x := Finset.mem_singleton.mp (hx ▸ hne.choose_spec)
    rw [hch]
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hyne
      by_contra hnot
      have hy_diff : y ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩
      exact hyne (Finset.mem_singleton.mp (hx ▸ hy_diff))
    · intro hys hyx
      have hx_diff : x ∈ Finset.univ \ s := hx ▸ Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp hx_diff).2 (hyx ▸ hys)
  · have hdiff : Finset.univ \ Finset.univ.erase i = {i} := by
      ext y; simp [eq_comm]
    have hne : (Finset.univ \ Finset.univ.erase i).Nonempty := by rw [hdiff]; exact Finset.singleton_nonempty i
    simp only [dif_pos hne]
    exact Finset.mem_singleton.mp (hdiff ▸ hne.choose_spec)
  · have hscard : s.card = n - 1 := (Finset.mem_powersetCard.mp hs).2
    have hdiff_card : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hscard]
      omega
    have hne : (Finset.univ \ s).Nonempty := Finset.card_pos.mp (by omega)
    simp only [dif_pos hne]
    set x := hne.choose
    have hx_not : x ∉ s := (Finset.mem_sdiff.mp hne.choose_spec).2
    have hs_eq : s = Finset.univ.erase x := by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdiff_card
      have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hne.choose_spec)
      ext z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hzs hzx; exact hx_not (hzx ▸ hzs)
      · intro hzne
        by_contra hnot
        have hz_diff : z ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩
        exact hzne (hxy ▸ Finset.mem_singleton.mp (hy ▸ hz_diff))
    rw [hs_eq]
    have hprod := Finset.mul_prod_erase Finset.univ a (Finset.mem_univ x)
    have hax : a x ≠ 0 := (ha x).ne'
    calc ∏ i ∈ Finset.univ.erase x, a i
        = (a x * ∏ i ∈ Finset.univ.erase x, a i) * (a x)⁻¹ := by field_simp [hax]
      _ = (∏ i : Fin n, a i) * (a x)⁻¹ := by rw [hprod]

private lemma two_mul_sigma_sub_two_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    2 * sigma a (n - 2) = sigma a n * ((∑ i : Fin n, (a i)⁻¹) ^ 2 - ∑ i : Fin n, (a i)⁻¹ ^ 2) := by
  have hpair : sigma a (n - 2) =
      sigma a n * ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ t, (a i)⁻¹ := by
    rw [sigma_n_eq_prod, Finset.mul_sum]
    unfold sigma
    refine Finset.sum_nbij' (fun s => Finset.univ \ s) (fun t => Finset.univ \ t)
      (fun s hs => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hs).2]; omega⟩)
      (fun t ht => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp ht).2]⟩)
      (fun s _ => by simp) (fun t _ => by simp) (fun s _ => ?_)
    have hdisj : Disjoint s (Finset.univ \ s) := disjoint_sdiff_self_right
    have hunion : s ∪ (Finset.univ \ s) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ s)
    have hprod_split : (∏ i ∈ s, a i) * (∏ i ∈ Finset.univ \ s, a i) = ∏ i : Fin n, a i := by
      rw [← Finset.prod_union hdisj, hunion]
    have hprod_ne : (∏ i ∈ Finset.univ \ s, a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (ha i).ne'
    rw [Finset.prod_inv_distrib]
    calc ∏ i ∈ s, a i
        = ((∏ i ∈ s, a i) * (∏ i ∈ Finset.univ \ s, a i)) * (∏ i ∈ Finset.univ \ s, a i)⁻¹ := by
          field_simp [hprod_ne]
      _ = (∏ i : Fin n, a i) * (∏ i ∈ Finset.univ \ s, a i)⁻¹ := by rw [hprod_split]
  have h2sum : 2 * ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ t, (a i)⁻¹ =
      (∑ i : Fin n, (a i)⁻¹) ^ 2 - ∑ i : Fin n, (a i)⁻¹ ^ 2 := by
    let x : Fin n → ℝ := fun i => (a i)⁻¹
    have hsq : (∑ i : Fin n, x i) ^ 2 =
        (∑ i : Fin n, x i ^ 2) + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, x p.1 * x p.2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      have hpart : (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)) =
          (Finset.univ.image fun i : Fin n => (i, i)) ∪ Finset.univ.offDiag := by
        ext ⟨i, j⟩
        simp only [Finset.mem_product, Finset.mem_univ, and_self, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq, Finset.mem_offDiag, true_and]
        constructor
        · intro _
          by_cases h : i = j
          · left; exact ⟨i, rfl, h⟩
          · right; exact h
        · intro _; trivial
      have hdisj : Disjoint (Finset.univ.image fun i : Fin n => (i, i)) Finset.univ.offDiag := by
        rw [Finset.disjoint_left]
        rintro ⟨i, j⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨k, _, hk⟩
        have hij : i = j := by cases hk; rfl
        exact (Finset.mem_offDiag.mp h2).2.2 hij
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => (sq (x i)).symm
    have hoff : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, x p.1 * x p.2 =
        2 * ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ t, x i := by
      have hlt_gt : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, x p.1 * x p.2 =
          (∑ p ∈ Finset.univ.offDiag.filter (fun p => p.1 < p.2), x p.1 * x p.2) +
          (∑ p ∈ Finset.univ.offDiag.filter (fun p => p.2 < p.1), x p.1 * x p.2) := by
        rw [← Finset.sum_union]
        · congr 1
          ext ⟨i, j⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
            true_and]
          constructor
          · intro hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hne, hlt⟩
            · exact Or.inr ⟨hne, hgt⟩
          · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
        · rw [Finset.disjoint_left]
          intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsymm : (∑ p ∈ Finset.univ.offDiag.filter (fun p => p.2 < p.1), x p.1 * x p.2) =
          ∑ p ∈ Finset.univ.offDiag.filter (fun p => p.1 < p.2), x p.1 * x p.2 := by
        refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1))
          (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1.symm, hp.2⟩)
          (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1.symm, hp.2⟩)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun p _ => mul_comm (x p.1) (x p.2))
      have hbij : (∑ p ∈ Finset.univ.offDiag.filter (fun p => p.1 < p.2), x p.1 * x p.2) =
          ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ t, x i := by
        refine Finset.sum_nbij'
          (fun p => ({p.1, p.2} : Finset (Fin n)))
          (fun t => if h : t.Nonempty then (t.min' h, t.max' h) else (⟨0, by omega⟩, ⟨0, by omega⟩))
          (fun p hp => by
            have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩)
          (fun t ht => by
            have hc : t.card = 2 := (Finset.mem_powersetCard.mp ht).2
            have hne : t.Nonempty := Finset.card_pos.mp (by omega)
            simp only [dif_pos hne, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
            have hlt : t.min' hne < t.max' hne := by
              by_contra hnot
              have hle : t.max' hne ≤ t.min' hne := not_lt.mp hnot
              have hsub : t ⊆ {t.min' hne} := fun z hz =>
                Finset.mem_singleton.mpr (le_antisymm ((t.le_max' z hz).trans hle) (t.min'_le z hz))
              have := Finset.card_le_card hsub
              simp at this; omega
            exact ⟨hlt.ne, hlt⟩)
          (fun p hp => by
            have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have hne : ({p.1, p.2} : Finset (Fin n)).Nonempty := ⟨p.1, by simp⟩
            simp only [dif_pos hne]
            apply Prod.ext
            · apply le_antisymm
              · exact Finset.min'_le _ _ (by simp)
              · refine Finset.le_min' _ hne _ fun z hz => ?_
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact le_rfl
                · rw [Finset.mem_singleton.mp hz']; exact hlt.le
            · apply le_antisymm
              · refine Finset.max'_le _ hne _ fun z hz => ?_
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hlt.le
                · rw [Finset.mem_singleton.mp hz']
              · exact Finset.le_max' _ _ (by simp))
          (fun t ht => by
            have hc : t.card = 2 := (Finset.mem_powersetCard.mp ht).2
            have hne : t.Nonempty := Finset.card_pos.mp (by omega)
            simp only [dif_pos hne]
            have hlt : t.min' hne < t.max' hne := by
              by_contra hnot
              have hle : t.max' hne ≤ t.min' hne := not_lt.mp hnot
              have hsub : t ⊆ {t.min' hne} := fun z hz =>
                Finset.mem_singleton.mpr (le_antisymm ((t.le_max' z hz).trans hle) (t.min'_le z hz))
              have := Finset.card_le_card hsub
              simp at this; omega
            have hsub : ({t.min' hne, t.max' hne} : Finset (Fin n)) ⊆ t := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.min'_mem t hne
              · rw [Finset.mem_singleton.mp hz']; exact Finset.max'_mem t hne
            exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hlt.ne, hc]))
          (fun p hp => by
            have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
            rw [Finset.prod_pair hne])
      rw [hlt_gt, hsymm, hbij]
      ring
    linarith
  rw [hpair, ← mul_assoc, mul_comm 2 (sigma a n), mul_assoc, h2sum]

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_15110.main := by
  intro n hn a hanti ha
  let i0 : Fin n := ⟨0, by omega⟩
  let x : Fin n → ℝ := fun i => (a i)⁻¹
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i => inv_pos.mpr (ha i)
  have hx_ge0 : ∀ i : Fin n, x i0 ≤ x i := fun i =>
    inv_anti₀ (ha i) (hanti (show i0 ≤ i from Nat.zero_le i.val))
  have hσn_pos : 0 < sigma a n := by
    rw [sigma_n_eq_prod]
    exact Finset.prod_pos fun i _ => ha i
  have h2n_pos : (0 : ℝ) < 2 ^ n := by positivity
  have hterm_ge : ∀ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
      2 ^ n * sigma a n * (x i ^ 2 - x i0 ^ 2) ≤
      2 ^ (n - 1) * Real.pi * (sigma a n / (a i0 * a i)) *
        (1 / Real.tan (Real.pi / 2 * (a i / a i0))) := by
    intro i _
    have ht0 : 0 < a i / a i0 := div_pos (ha i) (ha i0)
    have ht1 : a i / a i0 ≤ 1 :=
      (div_le_one (ha i0)).mpr (hanti (show i0 ≤ i from Nat.zero_le i.val))
    have hcot := pi_div_two_mul_cot_ge (a i / a i0) ht0 ht1
    have h2pow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hcoeff_pos : 0 < 2 ^ n * sigma a n * x i ^ 2 :=
      mul_pos (mul_pos h2n_pos hσn_pos) (sq_pos_of_pos (hx_pos i))
    have hmul := mul_le_mul_of_nonneg_left hcot hcoeff_pos.le
    have hlhs : 2 ^ n * sigma a n * x i ^ 2 * (1 - (a i / a i0) ^ 2) =
        2 ^ n * sigma a n * (x i ^ 2 - x i0 ^ 2) := by
      dsimp only [x]
      have ha0 : a i0 ≠ 0 := (ha i0).ne'
      have hai : a i ≠ 0 := (ha i).ne'
      field_simp [ha0, hai]
    have hrhs : 2 ^ n * sigma a n * x i ^ 2 *
          (Real.pi / 2 * (a i / a i0) * (1 / Real.tan (Real.pi / 2 * (a i / a i0)))) =
        2 ^ (n - 1) * Real.pi * (sigma a n / (a i0 * a i)) *
          (1 / Real.tan (Real.pi / 2 * (a i / a i0))) := by
      dsimp only [x]
      rw [h2pow]
      have ha0 : a i0 ≠ 0 := (ha i0).ne'
      have hai : a i ≠ 0 := (ha i).ne'
      field_simp [ha0, hai]
    rwa [hlhs, hrhs] at hmul
  have hsum_ge := Finset.sum_le_sum hterm_ge
  have hfilter_eq : Finset.univ.filter (fun i : Fin n => 0 < i.val) = Finset.univ.erase i0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
      Fin.ext_iff, i0, Fin.val_mk]
    omega
  have hsum_x2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
      2 ^ n * sigma a n * (x i ^ 2 - x i0 ^ 2) =
      2 ^ n * sigma a n * ((∑ i : Fin n, x i ^ 2) - (n : ℝ) * x i0 ^ 2) := by
    rw [hfilter_eq, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ i ∈ Finset.univ.erase i0, x i ^ 2 = (∑ i : Fin n, x i ^ 2) - x i0 ^ 2 := by
      have := Finset.add_sum_erase Finset.univ (fun i => x i ^ 2) (Finset.mem_univ i0)
      linarith
    have h2 : ∑ _ ∈ Finset.univ.erase i0, x i0 ^ 2 = ((n : ℝ) - 1) * x i0 ^ 2 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [h1, h2]
    ring
  have hσ2 : 2 ^ (n + 1) * sigma a (n - 2) =
      2 ^ n * sigma a n * ((∑ i : Fin n, x i) ^ 2 - ∑ i : Fin n, x i ^ 2) := by
    have h := two_mul_sigma_sub_two_eq hn a ha
    have hpow : (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 := pow_succ (2 : ℝ) n
    rw [hpow, mul_assoc, h]
    ring
  have hσ1 : ((n : ℝ) - 1) / (n : ℝ) * 2 ^ n * (sigma a (n - 1) ^ 2 / sigma a n) =
      2 ^ n * sigma a n * (((n : ℝ) - 1) / (n : ℝ) * (∑ i : Fin n, x i) ^ 2) := by
    rw [sigma_pred_eq (by omega) a ha]
    dsimp only [x]
    have hne : sigma a n ≠ 0 := hσn_pos.ne'
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hne, hn0]
  have hsum_x_ge : (n : ℝ) * x i0 ≤ ∑ i : Fin n, x i := by
    calc (n : ℝ) * x i0 = ∑ _ : Fin n, x i0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, x i := Finset.sum_le_sum fun i _ => hx_ge0 i
  have hcore : ((n : ℝ) - 1) / (n : ℝ) * (∑ i : Fin n, x i) ^ 2 ≤
      ((∑ i : Fin n, x i ^ 2) - (n : ℝ) * x i0 ^ 2) +
        ((∑ i : Fin n, x i) ^ 2 - ∑ i : Fin n, x i ^ 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq_ge : ((n : ℝ) * x i0) ^ 2 ≤ (∑ i : Fin n, x i) ^ 2 := by
      have hnn : 0 ≤ (n : ℝ) * x i0 := mul_nonneg hn_pos.le (hx_pos i0).le
      nlinarith
    have hdiff : ((∑ i : Fin n, x i ^ 2) - (n : ℝ) * x i0 ^ 2) +
        ((∑ i : Fin n, x i) ^ 2 - ∑ i : Fin n, x i ^ 2) -
        ((n : ℝ) - 1) / (n : ℝ) * (∑ i : Fin n, x i) ^ 2 =
        ((∑ i : Fin n, x i) ^ 2 - ((n : ℝ) * x i0) ^ 2) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    have hdiv_nn : 0 ≤ ((∑ i : Fin n, x i) ^ 2 - ((n : ℝ) * x i0) ^ 2) / (n : ℝ) :=
      div_nonneg (sub_nonneg.mpr hsq_ge) hn_pos.le
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hcore (mul_pos h2n_pos hσn_pos).le
  rw [ge_iff_le, hσ1, hσ2]
  rw [hsum_x2] at hsum_ge
  linarith
