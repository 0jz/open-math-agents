import OMAStatements.S_mo_486333

namespace OMA.S_mo_486333

open MeasureTheory Set
open scoped ENNReal

private lemma measurableSet_simplex : MeasurableSet simplex := by
  have h1 : MeasurableSet {p : Point | 0 ≤ p.1} :=
    measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : Point | 0 ≤ p.2.1} :=
    measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
  have h3 : MeasurableSet {p : Point | 0 ≤ p.2.2} :=
    measurableSet_le measurable_const (measurable_snd.comp measurable_snd)
  have h4 : MeasurableSet {p : Point | p.1 + p.2.1 + p.2.2 ≤ 1} :=
    measurableSet_le
      ((measurable_fst.add (measurable_fst.comp measurable_snd)).add
        (measurable_snd.comp measurable_snd))
      measurable_const
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext p
  simp [simplex, and_assoc]

private lemma lintegral_comp_div_real {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ℝ, f (x / c) = ENNReal.ofReal c * ∫⁻ x : ℝ, f x := by
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hc)
  have hmap := Real.map_volume_mul_left hc'
  have hmeas : Measurable (fun x : ℝ => c⁻¹ * x) := measurable_const.mul measurable_id
  have h1 : ∫⁻ x : ℝ, f (c⁻¹ * x) = ∫⁻ y : ℝ, f y ∂(Measure.map (fun x => c⁻¹ * x) volume) :=
    (lintegral_map hf hmeas).symm
  rw [hmap, lintegral_smul_measure, inv_inv, abs_of_pos hc, smul_eq_mul] at h1
  simpa [div_eq_inv_mul] using h1

private lemma lintegral_comp_sub_div_real {t c : ℝ} (hc : 0 < c) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x : ℝ, f ((x - t) / c) = ENNReal.ofReal c * ∫⁻ x : ℝ, f x := by
  have h1 : ∫⁻ x : ℝ, f ((x - t) / c) = ∫⁻ x : ℝ, f (x / c) :=
    lintegral_sub_right_eq_self (fun x => f (x / c)) t
  rw [h1]
  exact lintegral_comp_div_real hc hf

private lemma pullback_mem_simplex_iff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (p : Point) :
    (p ∈ simplex ∧ t < p.1) ↔ (pullback t p ∈ simplex ∧ 0 < (pullback t p).1) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  simp only [simplex, pullback, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hp2, hp3, hsum⟩, htp⟩
    refine ⟨⟨div_nonneg (by linarith) (le_of_lt h1t),
      div_nonneg hp2 (le_of_lt h1t),
      div_nonneg hp3 (le_of_lt h1t), ?_⟩, div_pos (by linarith) h1t⟩
    rw [← add_div, ← add_div, div_le_one h1t]
    linarith
  · rintro ⟨⟨_, hq2, hq3, hsum⟩, hq1⟩
    have hp1 : t < p.1 := by
      have := (div_pos_iff_of_pos_right h1t).mp hq1
      linarith
    have hp2 : 0 ≤ p.2.1 := by
      have := (div_nonneg_iff.mp hq2).resolve_right (by intro h; linarith)
      exact this.1
    have hp3 : 0 ≤ p.2.2 := by
      have := (div_nonneg_iff.mp hq3).resolve_right (by intro h; linarith)
      exact this.1
    refine ⟨⟨by linarith, hp2, hp3, ?_⟩, hp1⟩
    rw [← add_div, ← add_div, div_le_one h1t] at hsum
    linarith

private lemma simplex_fst_eq_zero_null : volume {p : Point | p ∈ simplex ∧ p.1 = 0} = 0 := by
  have hsub : {p : Point | p ∈ simplex ∧ p.1 = 0} ⊆ ({0} : Set ℝ) ×ˢ Set.univ := by
    intro p hp; exact ⟨hp.2, trivial⟩
  refine measure_mono_null hsub ?_
  change (volume.prod (volume : Measure (ℝ × ℝ))) (({0} : Set ℝ) ×ˢ Set.univ) = 0
  rw [Measure.prod_prod]
  simp

private lemma simplex_fst_eq_one_null : volume {p : Point | p ∈ simplex ∧ p.1 = 1} = 0 := by
  have hsub : {p : Point | p ∈ simplex ∧ p.1 = 1} ⊆ ({1} : Set ℝ) ×ˢ Set.univ := by
    intro p hp; exact ⟨hp.2, trivial⟩
  refine measure_mono_null hsub ?_
  change (volume.prod (volume : Measure (ℝ × ℝ))) (({1} : Set ℝ) ×ˢ Set.univ) = 0
  rw [Measure.prod_prod]
  simp

private lemma lintegral_pullback_simplex {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {h : Point → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p in {p : Point | p ∈ simplex ∧ t < p.1}, h (pullback t p) =
      ENNReal.ofReal ((1 - t) ^ 3) * ∫⁻ q, h q ∂μ := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let S : Set Point := {q : Point | q ∈ simplex ∧ 0 < q.1}
  have hS_meas : MeasurableSet S :=
    measurableSet_simplex.inter (measurableSet_lt measurable_const measurable_fst)
  let T : Set Point := {p : Point | p ∈ simplex ∧ t < p.1}
  have hT_meas : MeasurableSet T :=
    measurableSet_simplex.inter (measurableSet_lt measurable_const measurable_fst)
  have h_ind : ∀ p : Point,
      T.indicator (fun p => h (pullback t p)) p =
        S.indicator h (pullback t p) := fun p => by
    by_cases hp : p ∈ T
    · have hq : pullback t p ∈ S := (pullback_mem_simplex_iff ht0 ht1 p).mp hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq]
    · have hq : pullback t p ∉ S := fun hq => hp ((pullback_mem_simplex_iff ht0 ht1 p).mpr hq)
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hq]
  rw [← lintegral_indicator hT_meas]
  simp_rw [h_ind]
  let F : Point → ℝ≥0∞ := S.indicator h
  have hF_meas : Measurable F := hh.indicator hS_meas
  have hpull_meas : Measurable (pullback t) :=
    ((measurable_fst.sub measurable_const).div_const _).prodMk
      (((measurable_fst.comp measurable_snd).div_const _).prodMk
        ((measurable_snd.comp measurable_snd).div_const _))
  change ∫⁻ p : ℝ × (ℝ × ℝ), F (pullback t p) ∂(volume.prod (volume.prod volume)) = _
  rw [lintegral_prod (fun p => F (pullback t p)) (hF_meas.comp hpull_meas).aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ yz : ℝ × ℝ, F (pullback t (x, yz)) ∂(volume.prod volume) =
        ENNReal.ofReal (1 - t) * (ENNReal.ofReal (1 - t) *
          ∫⁻ yz : ℝ × ℝ, F ((x - t) / (1 - t), yz) ∂(volume.prod volume)) := fun x => by
    have hF1 : Measurable (fun yz : ℝ × ℝ => F ((x - t) / (1 - t), yz)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hF1_pull : Measurable (fun yz : ℝ × ℝ =>
        F ((x - t) / (1 - t), yz.1 / (1 - t), yz.2 / (1 - t))) :=
      hF1.comp ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _))
    rw [lintegral_prod (fun yz : ℝ × ℝ => F (pullback t (x, yz))) hF1_pull.aemeasurable]
    have hy : ∀ y : ℝ,
        ∫⁻ z : ℝ, F ((x - t) / (1 - t), y / (1 - t), z / (1 - t)) =
          ENNReal.ofReal (1 - t) * ∫⁻ z : ℝ, F ((x - t) / (1 - t), y / (1 - t), z) := fun y =>
      lintegral_comp_div_real h1t
        (hF_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    dsimp only [pullback]
    simp_rw [hy]
    rw [lintegral_const_mul _]
    · congr 1
      have hmy : Measurable (fun y : ℝ => ∫⁻ z : ℝ, F ((x - t) / (1 - t), y, z)) :=
        (hF_meas.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right'
      rw [lintegral_comp_div_real h1t hmy, lintegral_prod _ hF1.aemeasurable]
    · exact ((hF_meas.comp (measurable_const.prodMk measurable_id)).lintegral_prod_right').comp
        (measurable_id.div_const _)
  simp_rw [hinner]
  have hmx : Measurable (fun u : ℝ => ∫⁻ yz : ℝ × ℝ, F (u, yz) ∂(volume.prod volume)) :=
    hF_meas.lintegral_prod_right'
  have hmx_sub : Measurable (fun x : ℝ => ∫⁻ yz : ℝ × ℝ, F ((x - t) / (1 - t), yz) ∂(volume.prod volume)) :=
    hmx.comp ((measurable_id.sub measurable_const).div_const _)
  have hmx_sub2 : Measurable (fun x : ℝ =>
      ENNReal.ofReal (1 - t) * ∫⁻ yz : ℝ × ℝ, F ((x - t) / (1 - t), yz) ∂(volume.prod volume)) :=
    measurable_const.mul hmx_sub
  rw [lintegral_const_mul _ hmx_sub2]
  rw [lintegral_const_mul _ hmx_sub]
  rw [lintegral_comp_sub_div_real h1t hmx]
  rw [← mul_assoc, ← mul_assoc]
  have hpow : ENNReal.ofReal (1 - t) * ENNReal.ofReal (1 - t) * ENNReal.ofReal (1 - t) =
      ENNReal.ofReal ((1 - t) ^ 3) := by
    rw [← ENNReal.ofReal_mul (le_of_lt h1t),
      ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt h1t) (le_of_lt h1t))]
    congr 1; ring
  rw [hpow]
  congr 1
  rw [← lintegral_prod _ hF_meas.aemeasurable]
  change ∫⁻ q : Point, S.indicator h q = ∫⁻ q, h q ∂(volume.restrict simplex)
  rw [lintegral_indicator hS_meas]
  have hS_ae : (S : Set Point) =ᵐ[volume] simplex := by
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr simplex_fst_eq_zero_null) fun q hq => ?_
    simp only [S, Set.mem_ofPred_eq] at hq ⊢
    exact propext ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_ne h.1 fun h0 => hq ⟨h, h0.symm⟩⟩⟩
  rw [Measure.restrict_congr_set hS_ae]

private lemma lintegral_one_sub_rpow_Ioo {u r : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr : -1 < r) :
    ∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1 - t) ^ r) =
      ENNReal.ofReal ((1 - (1 - u) ^ (r + 1)) / (r + 1)) := by
  have hmeas_ioo : MeasurableSet (Ioo (0 : ℝ) u) := measurableSet_Ioo
  have hsub : ∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1 - t) ^ r) =
      ∫⁻ s in Ioo (1 - u) 1, ENNReal.ofReal (s ^ r) := by
    rw [← lintegral_indicator hmeas_ioo, ← lintegral_indicator measurableSet_Ioo]
    rw [← lintegral_sub_left_eq_self
      (fun t => (Ioo 0 u).indicator (fun t => ENNReal.ofReal ((1 - t) ^ r)) t) 1]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo (1 - u) 1
    · have ht : 1 - s ∈ Ioo 0 u := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hs, sub_sub_cancel]
    · have ht : 1 - s ∉ Ioo 0 u := fun ht => hs ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hs]
  rw [hsub]
  have hle : 1 - u ≤ 1 := by linarith
  have hint_iv : IntervalIntegrable (fun s : ℝ => s ^ r) volume (1 - u) 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hint_ioc : IntegrableOn (fun s : ℝ => s ^ r) (Ioc (1 - u) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (1 - u) 1)] (fun s : ℝ => s ^ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg (by linarith [hs.1]) r
  have hioo_eq : volume.restrict (Ioo (1 - u) 1) = volume.restrict (Ioc (1 - u) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hioo_eq, ← ofReal_integral_eq_lintegral_ofReal hint_ioc hnn]
  rw [← intervalIntegral.integral_of_le hle]
  rw [integral_rpow (Or.inl hr), Real.one_rpow]

private lemma measurable_J_integrand (a : ℝ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun pt : Point × ℝ =>
      (Ioo (0 : ℝ) pt.1.1).indicator
        (fun t => ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t pt.1)) pt.2) := by
  have hset : MeasurableSet {pt : Point × ℝ | 0 < pt.2 ∧ pt.2 < pt.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  have hpull : Measurable (fun pt : Point × ℝ => pullback pt.2 pt.1) :=
    (((measurable_fst.comp measurable_fst).sub measurable_snd).div
        (measurable_const.sub measurable_snd)).prodMk
      ((((measurable_fst.comp (measurable_snd.comp measurable_fst)).div
          (measurable_const.sub measurable_snd))).prodMk
        (((measurable_snd.comp (measurable_snd.comp measurable_fst)).div
          (measurable_const.sub measurable_snd))))
  have hval : Measurable (fun pt : Point × ℝ =>
      ENNReal.ofReal ((1 - pt.2) ^ (-a)) * f (pullback pt.2 pt.1)) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub measurable_snd).pow_const (-a))).mul (hf.comp hpull)
  have heq : (fun pt : Point × ℝ =>
      (Ioo (0 : ℝ) pt.1.1).indicator
        (fun t => ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t pt.1)) pt.2) =
      {pt : Point × ℝ | 0 < pt.2 ∧ pt.2 < pt.1.1}.indicator
        (fun pt : Point × ℝ => ENNReal.ofReal ((1 - pt.2) ^ (-a)) * f (pullback pt.2 pt.1)) := by
    ext ⟨p, t⟩
    dsimp only
    by_cases h : 0 < t ∧ t < p.1
    · have h1 : t ∈ Ioo (0 : ℝ) p.1 := h
      have h2 : (p, t) ∈ {pt : Point × ℝ | 0 < pt.2 ∧ pt.2 < pt.1.1} := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : t ∉ Ioo (0 : ℝ) p.1 := h
      have h2 : (p, t) ∉ {pt : Point × ℝ | 0 < pt.2 ∧ pt.2 < pt.1.1} := h
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [heq]
  exact hval.indicator hset

private lemma measurable_J (a : ℝ) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    Measurable (J a f) := by
  have hJ : J a f = fun p => ∫⁻ t : ℝ,
      (Ioo (0 : ℝ) p.1).indicator
        (fun t => ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t p)) t := by
    ext p
    rw [J, lintegral_indicator measurableSet_Ioo]
  rw [hJ]
  exact (measurable_J_integrand a hf).lintegral_prod_right'

private lemma lintegral_J_measurable {a : ℝ} (ha : a < 4) {f : Point → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, J a f p ∂μ = ENNReal.ofReal (1 / (4 - a)) * ∫⁻ q, f q ∂μ := by
  have hmeas_uncurry := measurable_J_integrand a hf
  have h1 : ∫⁻ p, J a f p ∂μ =
      ∫⁻ p, (∫⁻ t in Ioo (0 : ℝ) 1,
        (Ioo (0 : ℝ) p.1).indicator
          (fun t => ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t p)) t) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_simplex] with p hp
    have hp1 : p.1 ≤ 1 := by linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    rw [J, ← lintegral_indicator measurableSet_Ioo]
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo 0 p.1
    · have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hp1⟩
      rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht]
    · by_cases ht1 : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht]
      · rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht]
  have : SFinite μ := by dsimp only [μ]; infer_instance
  rw [h1, lintegral_lintegral_swap hmeas_uncurry.aemeasurable]
  have hinner : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫⁻ p, (Ioo (0 : ℝ) p.1).indicator
          (fun t => ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t p)) t ∂μ =
        ENNReal.ofReal ((1 - t) ^ (3 - a)) * ∫⁻ q, f q ∂μ := fun t ht => by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hmeas_gt : MeasurableSet {p : Point | p ∈ simplex ∧ t < p.1} :=
      measurableSet_simplex.inter (measurableSet_lt measurable_const measurable_fst)
    have heq : ∫⁻ p, (Ioo (0 : ℝ) p.1).indicator
          (fun t => ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t p)) t ∂μ =
        ∫⁻ p in {p : Point | p ∈ simplex ∧ t < p.1},
          ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t p) := by
      dsimp only [μ]
      rw [← lintegral_indicator measurableSet_simplex, ← lintegral_indicator hmeas_gt]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ simplex
      · by_cases htp : t < p.1
        · have ht_mem : t ∈ Ioo (0 : ℝ) p.1 := ⟨ht.1, htp⟩
          have hp_gt : p ∈ {p : Point | p ∈ simplex ∧ t < p.1} := ⟨hp, htp⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem ht_mem, Set.indicator_of_mem hp_gt]
        · have ht_nmem : t ∉ Ioo (0 : ℝ) p.1 := fun h => htp h.2
          have hp_ngt : p ∉ {p : Point | p ∈ simplex ∧ t < p.1} := fun h => htp h.2
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem ht_nmem, Set.indicator_of_notMem hp_ngt]
      · have hp_ngt : p ∉ {p : Point | p ∈ simplex ∧ t < p.1} := fun h => hp h.1
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp_ngt]
    rw [heq]
    have hpull_meas : Measurable (pullback t) :=
      ((measurable_fst.sub measurable_const).div_const _).prodMk
        (((measurable_fst.comp measurable_snd).div_const _).prodMk
          ((measurable_snd.comp measurable_snd).div_const _))
    have hf_pull : Measurable (fun p : Point => f (pullback t p)) := hf.comp hpull_meas
    rw [lintegral_const_mul _ hf_pull]
    rw [lintegral_pullback_simplex (le_of_lt ht.1) ht.2 hf, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1t) (-a))]
    congr 1
    rw [show (1 - t) ^ (3 : ℕ) = (1 - t) ^ (3 : ℝ) by norm_cast, ← Real.rpow_add h1t]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hmt : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ (3 - a))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const (3 - a))
  rw [lintegral_mul_const _ hmt]
  rw [lintegral_one_sub_rpow_Ioo zero_le_one le_rfl (by linarith)]
  have h0 : (1 - (1 : ℝ)) ^ (3 - a + 1) = 0 := by
    rw [sub_self, Real.zero_rpow (by linarith)]
  rw [h0, sub_zero, show 3 - a + 1 = 4 - a by ring]

private lemma J_congr_ae {a : ℝ} (ha : a < 4) {f₁ f₂ : Point → ℝ≥0∞}
    (h : f₁ =ᵐ[μ] f₂) : J a f₁ =ᵐ[μ] J a f₂ := by
  have hnull : μ {q : Point | f₁ q ≠ f₂ q} = 0 := h
  obtain ⟨N, hsub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hnull
  let indN : Point → ℝ≥0∞ := N.indicator (fun _ => 1)
  have hindN_meas : Measurable indN := measurable_const.indicator hN_meas
  have hint_zero : ∫⁻ p, J a indN p ∂μ = 0 := by
    rw [lintegral_J_measurable ha hindN_meas]
    dsimp only [indN]
    rw [lintegral_indicator hN_meas]
    simp [hN_null]
  have hae_zero : J a indN =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff (measurable_J a hindN_meas)).mp hint_zero
  filter_upwards [hae_zero, ae_restrict_mem measurableSet_simplex] with p hp0 hpS
  have hp1 : p.1 ≤ 1 := by linarith [hpS.1, hpS.2.1, hpS.2.2.1, hpS.2.2.2]
  have hJ0 : ∫⁻ t in Ioo 0 p.1, ENNReal.ofReal ((1 - t) ^ (-a)) * indN (pullback t p) = 0 := hp0
  have hmeas_t : Measurable (fun t : ℝ =>
      ENNReal.ofReal ((1 - t) ^ (-a)) * indN (pullback t p)) := by
    have hpull : Measurable (fun t : ℝ => pullback t p) :=
      ((measurable_const.sub measurable_id).div (measurable_const.sub measurable_id)).prodMk
        ((measurable_const.div (measurable_const.sub measurable_id)).prodMk
          (measurable_const.div (measurable_const.sub measurable_id)))
    exact (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const (-a))).mul
      (hindN_meas.comp hpull)
  have ht_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 p.1)),
      ENNReal.ofReal ((1 - t) ^ (-a)) * indN (pullback t p) = 0 :=
    (lintegral_eq_zero_iff hmeas_t).mp hJ0
  refine lintegral_congr_ae ?_
  filter_upwards [ht_ae, ae_restrict_mem measurableSet_Ioo] with t ht0 ht_mem
  have h1t : 0 < 1 - t := by linarith [ht_mem.2]
  have hpos : 0 < ENNReal.ofReal ((1 - t) ^ (-a)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h1t (-a))
  have hnotN : pullback t p ∉ N := by
    intro hmem
    dsimp only [indN] at ht0
    rw [Set.indicator_of_mem hmem, mul_one] at ht0
    exact (ne_of_gt hpos) ht0
  have heq : f₁ (pullback t p) = f₂ (pullback t p) := by
    by_contra hne
    exact hnotN (hsub hne)
  rw [heq]

private lemma aemeasurable_J {a : ℝ} (ha : a < 4) {f : Point → ℝ≥0∞} (hf : AEMeasurable f μ) :
    AEMeasurable (J a f) μ :=
  (measurable_J a hf.measurable_mk).aemeasurable.congr (J_congr_ae ha hf.ae_eq_mk.symm)

private lemma lintegral_J {a : ℝ} (ha : a < 4) {f : Point → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ p, J a f p ∂μ = ENNReal.ofReal (1 / (4 - a)) * ∫⁻ q, f q ∂μ := by
  rw [lintegral_congr_ae (J_congr_ae ha hf.ae_eq_mk)]
  rw [lintegral_J_measurable ha hf.measurable_mk]
  rw [lintegral_congr_ae hf.ae_eq_mk.symm]

private lemma pullback_comp {t s : ℝ} (ht : t ≠ 1) (hs : s ≠ 1) (p : Point) :
    pullback s (pullback t p) = pullback (t + (1 - t) * s) p := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have h1u : 1 - (t + (1 - t) * s) = (1 - t) * (1 - s) := by ring
  have h1u_ne : 1 - (t + (1 - t) * s) ≠ 0 := by rw [h1u]; exact mul_ne_zero h1t h1s
  simp only [pullback, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1u]; field_simp; ring
  · rw [h1u]; field_simp
  · rw [h1u]; field_simp

private lemma J_comp_identity {f : Point → ℝ≥0∞} (hf : Measurable f) {p : Point}
    (hp1 : p.1 < 1) :
    (2 / 3 : ℝ≥0∞) * J (7 / 3) (J 3 f) p + J (7 / 3) f p = J 3 f p := by
  have hinner_u : ∀ t ∈ Ioo (0 : ℝ) p.1,
      J 3 f (pullback t p) =
        ∫⁻ u in Ioo t p.1,
          ENNReal.ofReal ((1 - t) ^ (2 : ℝ) * (1 - u) ^ (-(3 : ℝ))) * f (pullback u p) := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have ht_ne : t ≠ 1 := by linarith [ht.2]
    dsimp only [J]
    have hfst : (pullback t p).1 = (p.1 - t) / (1 - t) := rfl
    rw [hfst, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have hG_meas : Measurable (fun s : ℝ =>
        (Ioo 0 ((p.1 - t) / (1 - t))).indicator
          (fun s => ENNReal.ofReal ((1 - s) ^ (-(3 : ℝ))) * f (pullback s (pullback t p))) s) := by
      have hpull_s : Measurable (fun s : ℝ => pullback s (pullback t p)) :=
        ((measurable_const.sub measurable_id).div (measurable_const.sub measurable_id)).prodMk
          ((measurable_const.div (measurable_const.sub measurable_id)).prodMk
            (measurable_const.div (measurable_const.sub measurable_id)))
      exact ((ENNReal.measurable_ofReal.comp
        ((measurable_const.sub measurable_id).pow_const (-(3 : ℝ)))).mul
          (hf.comp hpull_s)).indicator measurableSet_Ioo
    have hsub := lintegral_comp_sub_div_real (t := t) h1t hG_meas
    have hdiv : ∫⁻ s : ℝ,
        (Ioo 0 ((p.1 - t) / (1 - t))).indicator
          (fun s => ENNReal.ofReal ((1 - s) ^ (-(3 : ℝ))) * f (pullback s (pullback t p))) s =
        ENNReal.ofReal ((1 - t)⁻¹) * ∫⁻ u : ℝ,
          (Ioo 0 ((p.1 - t) / (1 - t))).indicator
            (fun s => ENNReal.ofReal ((1 - s) ^ (-(3 : ℝ))) * f (pullback s (pullback t p)))
            ((u - t) / (1 - t)) := by
      rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt h1t)),
        inv_mul_cancel₀ (ne_of_gt h1t), ENNReal.ofReal_one, one_mul]
    have hG_comp : Measurable (fun u : ℝ =>
        (Ioo 0 ((p.1 - t) / (1 - t))).indicator
          (fun s => ENNReal.ofReal ((1 - s) ^ (-(3 : ℝ))) * f (pullback s (pullback t p)))
          ((u - t) / (1 - t))) :=
      hG_meas.comp ((measurable_id.sub measurable_const).div_const _)
    rw [hdiv, ← lintegral_const_mul _ hG_comp]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Ioo t p.1
    · have hs_mem : (u - t) / (1 - t) ∈ Ioo 0 ((p.1 - t) / (1 - t)) :=
        ⟨div_pos (sub_pos.mpr hu.1) h1t,
          (div_lt_div_iff_of_pos_right h1t).mpr (sub_lt_sub_right hu.2 t)⟩
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hs_ne : (u - t) / (1 - t) ≠ 1 := by
        intro h
        have := (div_eq_one_iff_eq (ne_of_gt h1t)).mp h
        linarith [hu.2]
      have h1s_eq : 1 - (u - t) / (1 - t) = (1 - u) / (1 - t) := by
        field_simp [ne_of_gt h1t]; ring
      have hcomp_u : t + (1 - t) * ((u - t) / (1 - t)) = u := by
        field_simp [ne_of_gt h1t]; ring
      rw [Set.indicator_of_mem hs_mem, Set.indicator_of_mem hu, pullback_comp ht_ne hs_ne p, hcomp_u]
      rw [← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt h1t))]
      congr 1
      rw [h1s_eq, Real.div_rpow (le_of_lt h1u) (le_of_lt h1t)]
      have hpow3 : ((1 - t) ^ (-(3 : ℝ)))⁻¹ = (1 - t) ^ (3 : ℝ) := by
        rw [← Real.rpow_neg (le_of_lt h1t), neg_neg]
      rw [div_eq_mul_inv, hpow3]
      have hstep : (1 - t)⁻¹ * ((1 - u) ^ (-(3 : ℝ)) * (1 - t) ^ (3 : ℝ)) =
          ((1 - t) ^ (-1 : ℝ) * (1 - t) ^ (3 : ℝ)) * (1 - u) ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg_one]; ring
      rw [hstep, ← Real.rpow_add h1t]
      norm_num
    · have hs_nmem : (u - t) / (1 - t) ∉ Ioo 0 ((p.1 - t) / (1 - t)) := fun hs =>
        hu ⟨by have := (div_pos_iff_of_pos_right h1t).mp hs.1; linarith,
          by have := (div_lt_div_iff_of_pos_right h1t).mp hs.2; linarith⟩
      rw [Set.indicator_of_notMem hs_nmem, Set.indicator_of_notMem hu, mul_zero]
  have hJ_double : J (7 / 3) (J 3 f) p =
      ∫⁻ u in Ioo 0 p.1,
        (∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1 - t) ^ (-(1 / 3 : ℝ)))) *
          (ENNReal.ofReal ((1 - u) ^ (-(3 : ℝ))) * f (pullback u p)) := by
    have hstep1 : J (7 / 3) (J 3 f) p =
        ∫⁻ t in Ioo 0 p.1, ∫⁻ u in Ioo 0 p.1,
          (Ioo t p.1).indicator (fun u =>
            ENNReal.ofReal ((1 - t) ^ (-(1 / 3 : ℝ))) *
              (ENNReal.ofReal ((1 - u) ^ (-(3 : ℝ))) * f (pullback u p))) u := by
      change ∫⁻ t in Ioo 0 p.1,
          ENNReal.ofReal ((1 - t) ^ (-(7 / 3 : ℝ))) * J 3 f (pullback t p) = _
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [hinner_u t ht]
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hpull_u : Measurable (fun u : ℝ => pullback u p) :=
        ((measurable_const.sub measurable_id).div (measurable_const.sub measurable_id)).prodMk
          ((measurable_const.div (measurable_const.sub measurable_id)).prodMk
            (measurable_const.div (measurable_const.sub measurable_id)))
      have hm_u : Measurable (fun u : ℝ =>
          ENNReal.ofReal ((1 - t) ^ (2 : ℝ) * (1 - u) ^ (-(3 : ℝ))) * f (pullback u p)) :=
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul ((measurable_const.sub measurable_id).pow_const (-(3 : ℝ))))).mul
            (hf.comp hpull_u)
      rw [← lintegral_const_mul _ hm_u]
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Ioo t p.1
      · have hu0 : u ∈ Ioo 0 p.1 := ⟨lt_trans ht.1 hu.1, hu.2⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu0, Set.indicator_of_mem hu]
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1t) _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1t) _)]
        congr 1
        rw [← mul_assoc, ← Real.rpow_add h1t]
        congr 2; norm_num
      · by_cases hu0 : u ∈ Ioo 0 p.1
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_mem hu0, Set.indicator_of_notMem hu]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu0]
    rw [hstep1]
    have hmeas_tu : Measurable (fun tu : ℝ × ℝ =>
        (Ioo tu.1 p.1).indicator (fun u =>
          ENNReal.ofReal ((1 - tu.1) ^ (-(1 / 3 : ℝ))) *
            (ENNReal.ofReal ((1 - u) ^ (-(3 : ℝ))) * f (pullback u p))) tu.2) := by
      have hset : MeasurableSet {tu : ℝ × ℝ | tu.1 < tu.2 ∧ tu.2 < p.1} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)
      have hpull_u : Measurable (fun tu : ℝ × ℝ => pullback tu.2 p) :=
        ((measurable_const.sub measurable_snd).div (measurable_const.sub measurable_snd)).prodMk
          ((measurable_const.div (measurable_const.sub measurable_snd)).prodMk
            (measurable_const.div (measurable_const.sub measurable_snd)))
      have hval : Measurable (fun tu : ℝ × ℝ =>
          ENNReal.ofReal ((1 - tu.1) ^ (-(1 / 3 : ℝ))) *
            (ENNReal.ofReal ((1 - tu.2) ^ (-(3 : ℝ))) * f (pullback tu.2 p))) :=
        (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_fst).pow_const _)).mul
          ((ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_snd).pow_const _)).mul
            (hf.comp hpull_u))
      have heq : (fun tu : ℝ × ℝ =>
          (Ioo tu.1 p.1).indicator (fun u =>
            ENNReal.ofReal ((1 - tu.1) ^ (-(1 / 3 : ℝ))) *
              (ENNReal.ofReal ((1 - u) ^ (-(3 : ℝ))) * f (pullback u p))) tu.2) =
          {tu : ℝ × ℝ | tu.1 < tu.2 ∧ tu.2 < p.1}.indicator (fun tu : ℝ × ℝ =>
            ENNReal.ofReal ((1 - tu.1) ^ (-(1 / 3 : ℝ))) *
              (ENNReal.ofReal ((1 - tu.2) ^ (-(3 : ℝ))) * f (pullback tu.2 p))) := by
        ext ⟨t, u⟩
        dsimp only
        by_cases h : t < u ∧ u < p.1
        · have h1 : u ∈ Ioo t p.1 := h
          have h2 : (t, u) ∈ {tu : ℝ × ℝ | tu.1 < tu.2 ∧ tu.2 < p.1} := h
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : u ∉ Ioo t p.1 := h
          have h2 : (t, u) ∉ {tu : ℝ × ℝ | tu.1 < tu.2 ∧ tu.2 < p.1} := h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [heq]
      exact hval.indicator hset
    rw [lintegral_lintegral_swap hmeas_tu.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hmc : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ (-(1 / 3 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const _)
    rw [← lintegral_mul_const _ hmc]
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo 0 u
    · have ht0 : t ∈ Ioo 0 p.1 := ⟨ht.1, lt_trans ht.2 hu.2⟩
      have hut : u ∈ Ioo t p.1 := ⟨ht.2, hu.2⟩
      rw [Set.indicator_of_mem ht0, Set.indicator_of_mem hut, Set.indicator_of_mem ht]
    · by_cases ht0 : t ∈ Ioo 0 p.1
      · have hut_n : u ∉ Ioo t p.1 := fun h => ht ⟨ht0.1, h.1⟩
        rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem hut_n, Set.indicator_of_notMem ht]
      · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht]
  rw [hJ_double]
  have hpull_u : Measurable (fun u : ℝ => pullback u p) :=
    ((measurable_const.sub measurable_id).div (measurable_const.sub measurable_id)).prodMk
      ((measurable_const.div (measurable_const.sub measurable_id)).prodMk
        (measurable_const.div (measurable_const.sub measurable_id)))
  have hmeas1 : Measurable (fun u : ℝ =>
      (∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1 - t) ^ (-(1 / 3 : ℝ)))) *
        (ENNReal.ofReal ((1 - u) ^ (-(3 : ℝ))) * f (pullback u p))) := by
    have hmeas_int : Measurable (fun u : ℝ =>
        ∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1 - t) ^ (-(1 / 3 : ℝ)))) := by
      have hset : MeasurableSet {ut : ℝ × ℝ | 0 < ut.2 ∧ ut.2 < ut.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)
      have h1 : (fun u : ℝ => ∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1 - t) ^ (-(1 / 3 : ℝ)))) =
          fun u => ∫⁻ t : ℝ, {ut : ℝ × ℝ | 0 < ut.2 ∧ ut.2 < ut.1}.indicator
            (fun ut => ENNReal.ofReal ((1 - ut.2) ^ (-(1 / 3 : ℝ)))) (u, t) := by
        ext u
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t => ?_
        by_cases h : 0 < t ∧ t < u
        · have h1 : t ∈ Ioo (0 : ℝ) u := h
          have h2 : (u, t) ∈ {ut : ℝ × ℝ | 0 < ut.2 ∧ ut.2 < ut.1} := h
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : t ∉ Ioo (0 : ℝ) u := h
          have h2 : (u, t) ∉ {ut : ℝ × ℝ | 0 < ut.2 ∧ ut.2 < ut.1} := h
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [h1]
      exact ((ENNReal.measurable_ofReal.comp
        ((measurable_const.sub measurable_snd).pow_const _)).indicator hset).lintegral_prod_right'
    exact hmeas_int.mul ((ENNReal.measurable_ofReal.comp
      ((measurable_const.sub measurable_id).pow_const _)).mul (hf.comp hpull_u))
  rw [← lintegral_const_mul _ hmeas1]
  dsimp only [J]
  have hmeas_cm : Measurable (fun u : ℝ =>
      (2 / 3 : ℝ≥0∞) *
        ((∫⁻ t in Ioo 0 u, ENNReal.ofReal ((1 - t) ^ (-(1 / 3 : ℝ)))) *
          (ENNReal.ofReal ((1 - u) ^ (-(3 : ℝ))) * f (pullback u p)))) :=
    measurable_const.mul hmeas1
  rw [← lintegral_add_left hmeas_cm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hu0 : 0 ≤ u := le_of_lt hu.1
  have hu1 : u ≤ 1 := le_of_lt (lt_trans hu.2 hp1)
  have h1u : 0 < 1 - u := by linarith [hu.2]
  rw [lintegral_one_sub_rpow_Ioo hu0 hu1 (by norm_num)]
  have h23 : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h23, ← mul_assoc, ← mul_assoc, ← add_mul]
  congr 1
  have hpow_le : (1 - u) ^ ((2 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one (le_of_lt h1u) (by linarith [hu.1]) (by norm_num)
  have hnum_nn : 0 ≤ (1 - (1 - u) ^ (-(1 / 3 : ℝ) + 1)) / (-(1 / 3 : ℝ) + 1) := by
    rw [show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
    exact div_nonneg (sub_nonneg.mpr hpow_le) (by norm_num)
  rw [← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hnum_nn),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) hnum_nn)
      (Real.rpow_nonneg (le_of_lt h1u) _)) (Real.rpow_nonneg (le_of_lt h1u) _)]
  congr 1
  rw [show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
  have hmul_rpow : (1 - u) ^ (2 / 3 : ℝ) * (1 - u) ^ (-(3 : ℝ)) = (1 - u) ^ (-(7 / 3 : ℝ)) := by
    rw [← Real.rpow_add h1u]; congr 1; norm_num
  have hcancel : 2 / 3 * ((1 - (1 - u) ^ (2 / 3 : ℝ)) / (2 / 3)) = 1 - (1 - u) ^ (2 / 3 : ℝ) := by
    ring
  rw [hcancel, sub_mul, one_mul, hmul_rpow, sub_add_cancel]

private lemma J_add (a : ℝ) (f₁ f₂ : Point → ℝ≥0∞) (hf₁ : Measurable f₁) (p : Point) :
    J a (fun q => f₁ q + f₂ q) p = J a f₁ p + J a f₂ p := by
  dsimp only [J]
  have hpull : Measurable (fun t : ℝ => pullback t p) :=
    ((measurable_const.sub measurable_id).div (measurable_const.sub measurable_id)).prodMk
      ((measurable_const.div (measurable_const.sub measurable_id)).prodMk
        (measurable_const.div (measurable_const.sub measurable_id)))
  simp_rw [mul_add]
  exact lintegral_add_left ((ENNReal.measurable_ofReal.comp
    ((measurable_const.sub measurable_id).pow_const (-a))).mul (hf₁.comp hpull)) _

private lemma J_const_mul (a : ℝ) (c : ℝ≥0∞) (f : Point → ℝ≥0∞) (hf : Measurable f) (p : Point) :
    J a (fun q => c * f q) p = c * J a f p := by
  dsimp only [J]
  have hpull : Measurable (fun t : ℝ => pullback t p) :=
    ((measurable_const.sub measurable_id).div (measurable_const.sub measurable_id)).prodMk
      ((measurable_const.div (measurable_const.sub measurable_id)).prodMk
        (measurable_const.div (measurable_const.sub measurable_id)))
  have hrew : (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ (-a)) * (c * f (pullback t p))) =
      fun t => c * (ENNReal.ofReal ((1 - t) ^ (-a)) * f (pullback t p)) := by
    ext t; ring
  rw [hrew]
  exact lintegral_const_mul c ((ENNReal.measurable_ofReal.comp
    ((measurable_const.sub measurable_id).pow_const (-a))).mul (hf.comp hpull))

private lemma J_mono (a : ℝ) {f₁ f₂ : Point → ℝ≥0∞} (hle : ∀ q, f₁ q ≤ f₂ q) (p : Point) :
    J a f₁ p ≤ J a f₂ p :=
  lintegral_mono fun t => by gcongr; exact hle (pullback t p)

private lemma ennreal_mul_div_cancel (a b c : ℝ≥0∞) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    (a / b) * (b / c) = a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc b⁻¹,
    ENNReal.inv_mul_cancel hb0 hbt, one_mul, ← div_eq_mul_inv]

private lemma w_main :
    ∀ g : Point → ℝ≥0∞, IsDensity g →
      IsSolution g (explicitSolution g) ∧
      ∀ f : Point → ℝ≥0∞, IsSolution g f → f =ᵐ[μ] explicitSolution g := by
  intro g ⟨hg_meas, hg_int⟩
  have hsol : IsSolution g (explicitSolution g) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (hg_meas.const_mul (3 / 5)).add ((aemeasurable_J (by norm_num) hg_meas).const_mul (2 / 5))
    · dsimp only [explicitSolution]
      rw [lintegral_add_left' (hg_meas.const_mul _)]
      rw [lintegral_const_mul'' _ hg_meas,
        lintegral_const_mul'' _ (aemeasurable_J (by norm_num) hg_meas)]
      rw [lintegral_J (by norm_num) hg_meas, hg_int]
      have h43 : ENNReal.ofReal (1 / (4 - (3 : ℝ))) = 1 := by norm_num
      rw [h43, mul_one, mul_one, mul_one, ← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    · let g₀ := hg_meas.mk g
      have hg₀_meas : Measurable g₀ := hg_meas.measurable_mk
      have hg_ae : g =ᵐ[μ] g₀ := hg_meas.ae_eq_mk
      have hJ3_ae : J 3 g =ᵐ[μ] J 3 g₀ := J_congr_ae (by norm_num) hg_ae
      have hexp_ae : explicitSolution g =ᵐ[μ] explicitSolution g₀ := by
        filter_upwards [hg_ae, hJ3_ae] with p hp1 hp2
        simp only [explicitSolution, hp1, hp2]
      have hJ73_ae : J (7 / 3) (explicitSolution g) =ᵐ[μ] J (7 / 3) (explicitSolution g₀) :=
        J_congr_ae (by norm_num) hexp_ae
      have hp1_ae : ∀ᵐ p ∂μ, p.1 < 1 := by
        have hnull : μ {p : Point | p ∈ simplex ∧ p.1 = 1} = 0 := by
          dsimp only [μ]
          rw [Measure.restrict_apply_eq_zero]
          · exact measure_mono_null Set.inter_subset_left simplex_fst_eq_one_null
          · exact measurableSet_simplex.inter (measurableSet_eq_fun measurable_fst measurable_const)
        filter_upwards [ae_restrict_mem measurableSet_simplex, compl_mem_ae_iff.mpr hnull] with
            p hpS hp1
        have hle : p.1 ≤ 1 := by linarith [hpS.1, hpS.2.1, hpS.2.2.1, hpS.2.2.2]
        exact lt_of_le_of_ne hle fun heq => hp1 ⟨hpS, heq⟩
      filter_upwards [ae_restrict_mem measurableSet_simplex, hp1_ae, hg_ae, hexp_ae, hJ73_ae] with
          p hpS hp1 hgp hexpp hJ73p
      rw [hexpp, hJ73p, hgp]
      have hexp_fn : explicitSolution g₀ = fun q => (3 / 5 : ℝ≥0∞) * g₀ q + (2 / 5 : ℝ≥0∞) * J 3 g₀ q :=
        rfl
      rw [hexp_fn]
      dsimp only
      rw [J_add (7 / 3) (fun q => (3 / 5 : ℝ≥0∞) * g₀ q) (fun q => (2 / 5 : ℝ≥0∞) * J 3 g₀ q)
        (measurable_const.mul hg₀_meas) p]
      rw [J_const_mul (7 / 3) (3 / 5) g₀ hg₀_meas p,
        J_const_mul (7 / 3) (2 / 5) (J 3 g₀) (measurable_J 3 hg₀_meas) p]
      have hid := J_comp_identity hg₀_meas hp1
      have hcoeff : (2 / 3 : ℝ≥0∞) * (3 / 5 : ℝ≥0∞) = 2 / 5 :=
        ennreal_mul_div_cancel 2 3 5 (by norm_num) (by norm_num)
      calc (3 / 5 : ℝ≥0∞) * g₀ p + (2 / 5 : ℝ≥0∞) * J 3 g₀ p
          = (3 / 5 : ℝ≥0∞) * g₀ p +
              (2 / 5 : ℝ≥0∞) * ((2 / 3 : ℝ≥0∞) * J (7 / 3) (J 3 g₀) p + J (7 / 3) g₀ p) := by
              rw [hid]
        _ = (2 / 3 : ℝ≥0∞) * ((3 / 5 : ℝ≥0∞) * J (7 / 3) g₀ p +
              (2 / 5 : ℝ≥0∞) * J (7 / 3) (J 3 g₀) p) + (3 / 5 : ℝ≥0∞) * g₀ p := by
              rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hcoeff]
              ring
  refine ⟨hsol, fun f ⟨⟨hf_meas, hf_int⟩, hf_eq⟩ => ?_⟩
  let h := explicitSolution g
  have hh_meas : AEMeasurable h μ := hsol.1.1
  have hh_int : ∫⁻ p, h p ∂μ = 1 := hsol.1.2
  have hh_eq : ∀ᵐ p ∂μ, h p = (2 / 3 : ℝ≥0∞) * J (7 / 3) h p + (3 / 5 : ℝ≥0∞) * g p := hsol.2
  let f₀ := hf_meas.mk f
  let h₀ := hh_meas.mk h
  have hf₀_meas : Measurable f₀ := hf_meas.measurable_mk
  have hh₀_meas : Measurable h₀ := hh_meas.measurable_mk
  have hf_ae : f =ᵐ[μ] f₀ := hf_meas.ae_eq_mk
  have hh_ae : h =ᵐ[μ] h₀ := hh_meas.ae_eq_mk
  let d : Point → ℝ≥0∞ := fun p => (f₀ p - h₀ p) + (h₀ p - f₀ p)
  have hd_meas : Measurable d := (hf₀_meas.sub hh₀_meas).add (hh₀_meas.sub hf₀_meas)
  have hf_le : ∀ q, f₀ q ≤ h₀ q + d q := fun q => by
    dsimp only [d]
    calc f₀ q ≤ h₀ q + (f₀ q - h₀ q) := le_add_tsub
      _ ≤ h₀ q + ((f₀ q - h₀ q) + (h₀ q - f₀ q)) := by gcongr; exact le_self_add
  have hh_le : ∀ q, h₀ q ≤ f₀ q + d q := fun q => by
    dsimp only [d]
    calc h₀ q ≤ f₀ q + (h₀ q - f₀ q) := le_add_tsub
      _ ≤ f₀ q + ((f₀ q - h₀ q) + (h₀ q - f₀ q)) := by gcongr; exact le_add_self
  have hJf_ae : J (7 / 3) f =ᵐ[μ] J (7 / 3) f₀ := J_congr_ae (by norm_num) hf_ae
  have hJh_ae : J (7 / 3) h =ᵐ[μ] J (7 / 3) h₀ := J_congr_ae (by norm_num) hh_ae
  have hd_le_ae : ∀ᵐ p ∂μ, d p ≤ (4 / 3 : ℝ≥0∞) * J (7 / 3) d p := by
    filter_upwards [hf_ae, hh_ae, hf_eq, hh_eq, hJf_ae, hJh_ae] with p hfp hhp hfeq hheq hJfp hJhp
    have h1 : f₀ p ≤ h₀ p + (2 / 3 : ℝ≥0∞) * J (7 / 3) d p := by
      rw [← hfp, ← hhp, hfeq, hheq, hJfp, hJhp]
      have hJle : J (7 / 3) f₀ p ≤ J (7 / 3) h₀ p + J (7 / 3) d p := by
        calc J (7 / 3) f₀ p ≤ J (7 / 3) (fun q => h₀ q + d q) p := J_mono (7 / 3) hf_le p
          _ = J (7 / 3) h₀ p + J (7 / 3) d p := J_add (7 / 3) h₀ d hh₀_meas p
      calc (2 / 3 : ℝ≥0∞) * J (7 / 3) f₀ p + (3 / 5 : ℝ≥0∞) * g p
          ≤ (2 / 3 : ℝ≥0∞) * (J (7 / 3) h₀ p + J (7 / 3) d p) + (3 / 5 : ℝ≥0∞) * g p := by gcongr
        _ = ((2 / 3 : ℝ≥0∞) * J (7 / 3) h₀ p + (3 / 5 : ℝ≥0∞) * g p) +
              (2 / 3 : ℝ≥0∞) * J (7 / 3) d p := by rw [mul_add]; ring
    have h2 : h₀ p ≤ f₀ p + (2 / 3 : ℝ≥0∞) * J (7 / 3) d p := by
      rw [← hfp, ← hhp, hfeq, hheq, hJfp, hJhp]
      have hJle : J (7 / 3) h₀ p ≤ J (7 / 3) f₀ p + J (7 / 3) d p := by
        calc J (7 / 3) h₀ p ≤ J (7 / 3) (fun q => f₀ q + d q) p := J_mono (7 / 3) hh_le p
          _ = J (7 / 3) f₀ p + J (7 / 3) d p := J_add (7 / 3) f₀ d hf₀_meas p
      calc (2 / 3 : ℝ≥0∞) * J (7 / 3) h₀ p + (3 / 5 : ℝ≥0∞) * g p
          ≤ (2 / 3 : ℝ≥0∞) * (J (7 / 3) f₀ p + J (7 / 3) d p) + (3 / 5 : ℝ≥0∞) * g p := by gcongr
        _ = ((2 / 3 : ℝ≥0∞) * J (7 / 3) f₀ p + (3 / 5 : ℝ≥0∞) * g p) +
              (2 / 3 : ℝ≥0∞) * J (7 / 3) d p := by rw [mul_add]; ring
    have h1' : f₀ p - h₀ p ≤ (2 / 3 : ℝ≥0∞) * J (7 / 3) d p := tsub_le_iff_left.mpr h1
    have h2' : h₀ p - f₀ p ≤ (2 / 3 : ℝ≥0∞) * J (7 / 3) d p := tsub_le_iff_left.mpr h2
    calc d p = (f₀ p - h₀ p) + (h₀ p - f₀ p) := rfl
      _ ≤ (2 / 3 : ℝ≥0∞) * J (7 / 3) d p + (2 / 3 : ℝ≥0∞) * J (7 / 3) d p := add_le_add h1' h2'
      _ = (4 / 3 : ℝ≥0∞) * J (7 / 3) d p := by
          rw [← add_mul, ← ENNReal.add_div]; norm_num
  have hd_int_le : ∫⁻ p, d p ∂μ ≤ (4 / 5 : ℝ≥0∞) * ∫⁻ p, d p ∂μ := by
    calc ∫⁻ p, d p ∂μ ≤ ∫⁻ p, (4 / 3 : ℝ≥0∞) * J (7 / 3) d p ∂μ := lintegral_mono_ae hd_le_ae
      _ = (4 / 3 : ℝ≥0∞) * ∫⁻ p, J (7 / 3) d p ∂μ :=
            lintegral_const_mul _ (measurable_J (7 / 3) hd_meas)
      _ = (4 / 3 : ℝ≥0∞) * (ENNReal.ofReal (1 / (4 - 7 / 3)) * ∫⁻ p, d p ∂μ) := by
            rw [lintegral_J_measurable (by norm_num) hd_meas]
      _ = (4 / 5 : ℝ≥0∞) * ∫⁻ p, d p ∂μ := by
            rw [← mul_assoc]
            congr 1
            have h35 : ENNReal.ofReal (1 / (4 - (7 / 3 : ℝ))) = 3 / 5 := by
              rw [show (1 / (4 - (7 / 3 : ℝ))) = 3 / 5 by norm_num,
                ENNReal.ofReal_div_of_pos (by norm_num)]
              norm_num
            rw [h35]
            exact ennreal_mul_div_cancel 4 3 5 (by norm_num) (by norm_num)
  have hd_int_ne_top : ∫⁻ p, d p ∂μ ≠ ⊤ := by
    have hle2 : ∫⁻ p, d p ∂μ ≤ 2 := by
      have h1 : ∀ p, d p ≤ f₀ p + h₀ p := fun p => add_le_add tsub_le_self tsub_le_self
      calc ∫⁻ p, d p ∂μ ≤ ∫⁻ p, (f₀ p + h₀ p) ∂μ := lintegral_mono h1
        _ = (∫⁻ p, f₀ p ∂μ) + ∫⁻ p, h₀ p ∂μ := lintegral_add_left hf₀_meas _
        _ = (∫⁻ p, f p ∂μ) + ∫⁻ p, h p ∂μ := by
              rw [lintegral_congr_ae hf_ae.symm, lintegral_congr_ae hh_ae.symm]
        _ = 2 := by rw [hf_int, hh_int]; norm_num
    exact ne_top_of_le_ne_top (by norm_num) hle2
  have hd_int_zero : ∫⁻ p, d p ∂μ = 0 := by
    by_contra hne
    have h45_lt : (4 / 5 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hlt : (4 / 5 : ℝ≥0∞) * ∫⁻ p, d p ∂μ < 1 * ∫⁻ p, d p ∂μ := by
      rw [mul_comm (4 / 5 : ℝ≥0∞), mul_comm (1 : ℝ≥0∞)]
      exact ENNReal.mul_lt_mul_right hne hd_int_ne_top h45_lt
    rw [one_mul] at hlt
    exact (not_lt_of_ge hd_int_le) hlt
  have hd_ae_zero : d =ᵐ[μ] 0 := (lintegral_eq_zero_iff hd_meas).mp hd_int_zero
  filter_upwards [hf_ae, hh_ae, hd_ae_zero] with p hfp hhp hd0
  change f p = h p
  rw [hfp, hhp]
  have hsub1 : f₀ p - h₀ p = 0 := (add_eq_zero.mp hd0).1
  have hsub2 : h₀ p - f₀ p = 0 := (add_eq_zero.mp hd0).2
  exact le_antisymm (tsub_eq_zero_iff_le.mp hsub1) (tsub_eq_zero_iff_le.mp hsub2)

end OMA.S_mo_486333

theorem OMA.solution : type_of% @OMA.S_mo_486333.main := OMA.S_mo_486333.w_main
