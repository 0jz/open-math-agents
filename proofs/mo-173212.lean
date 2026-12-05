import OMAStatements.S_mo_173212

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace OMA.Circ
open OMA.S_mo_173212

noncomputable def box (u : ℝ) : Measure ℝ := volume.restrict (Icc 0 u)
instance (u : ℝ) : IsFiniteMeasure (box u) := by unfold box; infer_instance
instance (u : ℝ) : NullSingletonClass (box u) := by unfold box; infer_instance
lemma ae_box (u : ℝ) : ∀ᵐ x ∂box u, x ∈ Icc 0 u := ae_restrict_mem measurableSet_Icc

lemma row_interval {b x u : ℝ} (hb : -1 < b) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    IntervalIntegrable (fun y => |y - x| ^ b) volume 0 u := by
  have hl (v : ℝ) (hv : 0 ≤ v) (h : v ≤ x) :
      IntervalIntegrable (fun y => |y - x| ^ b) volume 0 v := by
    have h₁ := (intervalIntegral.intervalIntegrable_rpow' (a := x) (b := x-v) hb).comp_sub_left x
    rw [sub_self, sub_sub_cancel] at h₁
    refine h₁.congr ?_
    rw [uIoc_of_le hv]
    intro y hy
    simp only [abs_of_nonpos (sub_nonpos.mpr (hy.2.trans h)), neg_sub]
  rcases le_total u x with huv | hxu
  · exact hl u hu huv
  · have h₂ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u-x) hb).comp_sub_right x
    rw [zero_add, sub_add_cancel] at h₂
    refine (hl x hx le_rfl).trans (h₂.congr ?_)
    rw [uIoc_of_le hxu]
    intro y hy
    simp only [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]

lemma row_integrable {b x u : ℝ} (hb : -1 < b) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    Integrable (fun y => |y - x| ^ b) (box u) := by
  change IntegrableOn _ (Icc 0 u) volume
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact (row_interval hb hu hx).1

lemma row_formula {b x u : ℝ} (hb : -1 < b) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    (b+1) * (∫ y, |y-x| ^ b ∂box u) =
      if x ≤ u then x ^ (b+1) + (u-x) ^ (b+1) else x ^ (b+1) - (x-u) ^ (b+1) := by
  have hp : 0 < b+1 := by linarith
  have hzero : (0 : ℝ) ^ (b+1) = 0 := Real.zero_rpow hp.ne'
  rw [box, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
  have hl (v : ℝ) (hv : 0 ≤ v) (hvx : v ≤ x) :
      (∫ y in 0..v, |y-x| ^ b) = (x ^ (b+1) - (x-v) ^ (b+1))/(b+1) := by
    calc
      _ = ∫ y in 0..v, (x-y) ^ b := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hv]
        intro y hy
        simp only [abs_of_nonpos (sub_nonpos.mpr (hy.2.trans hvx)), neg_sub]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun z : ℝ => z ^ b) x,
          integral_rpow (Or.inl hb), sub_zero]
  split_ifs with h
  · have hr : (∫ y in x..u, |y-x| ^ b) = (u-x) ^ (b+1) / (b+1) := by
      calc
        _ = ∫ y in x..u, (y-x) ^ b := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le h]
          intro y hy
          simp only [abs_of_nonneg (sub_nonneg.mpr hy.1)]
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_right (fun z : ℝ => z ^ b) x,
            integral_rpow (Or.inl hb), sub_self, hzero, sub_zero]
    have hi := row_interval hb hu hx
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (row_interval hb hx hx) (hi.mono_set (by rw [uIcc_of_le h, uIcc_of_le hu]; exact Icc_subset_Icc_left hx)),
      hl x hx le_rfl, hr, sub_self, hzero, sub_zero]
    field_simp
  · rw [hl u hu (le_of_not_ge h)]
    field_simp

noncomputable def kern (b : ℝ) (z : ℝ × ℝ) : ℝ := (b+1) * |z.2-z.1| ^ b
lemma kern_meas (b : ℝ) : Measurable (kern b) := by unfold kern; fun_prop
lemma kern_nonneg {b : ℝ} (hb : -1 < b) (z : ℝ × ℝ) : 0 ≤ kern b z :=
  mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
noncomputable def row (b u x : ℝ) : ℝ := ∫ y, kern b (x,y) ∂box u
noncomputable def pair (b u v : ℝ) : Measure (ℝ × ℝ) :=
  ((box u).prod (box v)).withDensity (fun z => ENNReal.ofReal (kern b z))

lemma row_eval {b u x : ℝ} (hb : -1 < b) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    row b u x = if x ≤ u then x ^ (b+1) + (u-x) ^ (b+1) else x ^ (b+1) - (x-u) ^ (b+1) := by
  simpa only [row, kern, integral_const_mul] using row_formula hb hu hx

lemma row_bound {b u x T : ℝ} (hb : -1 < b) (hb' : b ≤ 0) (hu : 0 ≤ u) (huT : u ≤ T)
    (hx : 0 ≤ x) (hxT : x ≤ T) (hT : 1 ≤ T) : row b u x ≤ 2*T := by
  have hp : 0 ≤ b+1 := by linarith
  have aux (r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T) : r ^ (b+1) ≤ T := calc
    _ ≤ T ^ (b+1) := Real.rpow_le_rpow hr hrT hp
    _ ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = T := Real.rpow_one T
  rw [row_eval hb hu hx]
  split_ifs with h
  · linarith [aux x hx hxT, aux (u-x) (by linarith) (by linarith)]
  · linarith [aux x hx hxT, Real.rpow_nonneg (show 0 ≤ x-u by linarith) (b+1)]

lemma kernel_integrable {b u v T : ℝ} (hb : -1 < b) (hb' : b ≤ 0) (huT : u ≤ T)
    (hv : 0 ≤ v) (hvT : v ≤ T) (hT : 1 ≤ T) : Integrable (kern b) ((box u).prod (box v)) := by
  rw [integrable_prod_iff (kern_meas b).aestronglyMeasurable]
  have hn (x y : ℝ) : ‖kern b (x,y)‖ = kern b (x,y) := Real.norm_of_nonneg (kern_nonneg hb _)
  simp only [hn]
  refine ⟨(ae_box u).mono (fun x hx => (row_integrable hb hv hx.1).const_mul (b+1)), ?_⟩
  apply (integrable_const (2*T)).mono' ((kern_meas b).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  filter_upwards [ae_box u] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg (fun y => kern_nonneg hb _))]
  exact row_bound hb hb' hv hvT hx.1 (hx.2.trans huT) hT

lemma pair_fst {b u v T : ℝ} (hb : -1 < b) (hb' : b ≤ 0) (huT : u ≤ T)
    (hv : 0 ≤ v) (hvT : v ≤ T) (hT : 1 ≤ T) :
    (pair b u v).map Prod.fst ≤ ENNReal.ofReal (2*T) • box T := by
  apply Measure.le_iff.mpr
  intro s hs
  have hs' : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext z; simp
  rw [Measure.map_apply measurable_fst hs, hs', pair, withDensity_apply _ (hs.prod MeasurableSet.univ),
    ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (kern_meas b).ennreal_ofReal.aemeasurable, Measure.smul_apply]
  calc
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (2*T) ∂box u := by
      apply lintegral_mono_ae
      filter_upwards [ae_mono (Measure.restrict_le_self : (box u).restrict s ≤ box u) (ae_box u)] with x hx
      have hi : Integrable (fun y => kern b (x,y)) (box v) := (row_integrable hb hv hx.1).const_mul (b+1)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => kern_nonneg hb (x,y))]
      exact ENNReal.ofReal_le_ofReal (row_bound hb hb' hv hvT hx.1 (hx.2.trans huT) hT)
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
      have hm : box u ≤ box T := Measure.restrict_mono (Icc_subset_Icc_right huT) le_rfl
      gcongr

lemma pair_swap (b u v : ℝ) : (pair b u v).map Prod.swap = pair b v u := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, pair, pair,
    withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs]
  have hw := (Measure.measurePreserving_swap (μ := box u) (ν := box v)).restrict_preimage hs
  rw [← hw.lintegral_comp_emb (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).measurableEmbedding]
  congr 1
  funext z
  simp [kern, abs_sub_comm]

lemma pair_snd {b u v T : ℝ} (hb : -1 < b) (hb' : b ≤ 0) (hu : 0 ≤ u)
    (huT : u ≤ T) (hvT : v ≤ T) (hT : 1 ≤ T) :
    (pair b u v).map Prod.snd ≤ ENNReal.ofReal (2*T) • box T := by
  have h := pair_fst hb hb' hvT hu huT hT
  rw [← pair_swap b u v, Measure.map_map measurable_fst measurable_swap] at h
  exact h

lemma mass_eval {b u v : ℝ} (hb : -1 < b) (hi : Integrable (kern b) ((box u).prod (box v))) :
    pair b u v univ = ENNReal.ofReal (∫ x, row b v x ∂box u) := by
  rw [pair, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (kern_nonneg hb)), integral_prod _ hi]
  rfl

lemma mass_lim {u v T : ℝ} (hu : 0 < u) (hv : 0 < v) (huT : u ≤ T) (hvT : v ≤ T) (hT : 1 ≤ T) :
    Tendsto (fun b => ∫ x, row b v x ∂box u) (𝓝[>] (-1)) (𝓝 (2 * min u v)) := by
  let g : ℝ → ℝ := (Icc 0 v).indicator (fun _ => 2)
  have hmass : (∫ x, g x ∂box u) = 2 * min u v := by
    have hh : Icc (0:ℝ) v ∩ Icc 0 u = Icc 0 (min u v) := by
      ext x
      simp only [mem_inter_iff, mem_Icc, le_min_iff]
      tauto
    rw [show g = _ from rfl, integral_indicator measurableSet_Icc, box,
      Measure.restrict_restrict measurableSet_Icc, hh]
    simp [le_of_lt (lt_min hu hv), mul_comm]
  rw [← hmass]
  have hb : ∀ᶠ b : ℝ in 𝓝[>] (-1), -1 < b := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2*T)
  · exact Eventually.of_forall fun b => (kern_meas b).stronglyMeasurable.integral_prod_right' |>.aestronglyMeasurable
  · have hb' : ∀ᶠ b : ℝ in 𝓝[>] (-1), b < 0 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [hb, hb'] with b hb hb'
    filter_upwards [ae_box u] with x hx
    have hh : 0 ≤ row b v x := integral_nonneg (fun y => kern_nonneg hb (x,y))
    rw [Real.norm_of_nonneg hh]
    exact row_bound hb hb'.le hv.le hvT hx.1 (hx.2.trans huT) hT
  · exact integrable_const _
  · filter_upwards [ae_box u, (box u).ae_ne 0, (box u).ae_ne v] with x hx hx0 hxv
    have hxpos := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun b : ℝ => a ^ (b+1)) (𝓝[>] (-1)) (𝓝 1) := by
      have hc : Continuous (fun b : ℝ => a ^ (b+1)) :=
        (Real.continuous_const_rpow ha.ne').comp (continuous_id.add continuous_const)
      simpa using (hc.continuousAt (x := (-1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1)))
    rcases lt_or_gt_of_ne hxv with h | h
    · rw [show g x = 2 by simp [g, hx.1, h.le]]
      refine (show Tendsto (fun b : ℝ => x ^ (b+1) + (v-x) ^ (b+1)) (𝓝[>] (-1)) (𝓝 2) by
        convert (ht x hxpos).add (ht (v-x) (sub_pos.mpr h)) using 1; norm_num).congr' ?_
      filter_upwards [hb] with b hb
      simp [row_eval hb hv.le hx.1, h.le]
    · rw [show g x = 0 by simp [g, not_le.mpr h]]
      refine (show Tendsto (fun b : ℝ => x ^ (b+1) - (x-v) ^ (b+1)) (𝓝[>] (-1)) (𝓝 0) by
        simpa using (ht x hxpos).sub (ht (x-v) (sub_pos.mpr h))).congr' ?_
      filter_upwards [hb] with b hb
      simp [row_eval hb hv.le hx.1, not_le.mpr h]

noncomputable def error (c : ℝ) (z : ℝ × ℝ) : ℝ := abs (|z.2-z.1| ^ c - 1)
lemma error_meas (c : ℝ) : Measurable (error c) := by unfold error; fun_prop
lemma error_bound {c r T : ℝ} (hc : |c| < 1/2) (hr : 0 < r) (hrT : r ≤ T) :
    |r ^ c - 1| ≤ r ^ (-(1/2):ℝ) + (T+1) := by
  have hlo := (abs_lt.mp hc).1.le
  have hhi := (abs_lt.mp hc).2.le
  have hn := Real.rpow_nonneg hr.le c
  have hn' := Real.rpow_nonneg hr.le (-(1/2):ℝ)
  have hb : r ^ c ≤ r ^ (-(1/2):ℝ) + T := by
    rcases le_total r 1 with h | h
    · have h' := Real.rpow_le_rpow_of_exponent_ge hr h hlo
      linarith
    · have h' := Real.rpow_le_rpow_of_exponent_le h (show c ≤ 1 by linarith)
      rw [Real.rpow_one] at h'
      linarith
  rw [abs_le]
  constructor <;> linarith

lemma ae_dist {T : ℝ} : ∀ᵐ z ∂(box T).prod (box T), 0 < |z.2-z.1| ∧ |z.2-z.1| ≤ T := by
  have hm : Measurable (fun z : ℝ × ℝ => |z.2-z.1|) := by fun_prop
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const))).mpr
  filter_upwards [ae_box T] with x hx
  filter_upwards [ae_box T, (box T).ae_ne x] with y hy hne
  change 0 < |y-x| ∧ |y-x| ≤ T
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr hne), abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩⟩

lemma error_results {T : ℝ} (hT : 1 ≤ T) :
    (∀ c : ℝ, |c| < 1/2 → Integrable (error c) ((box T).prod (box T))) ∧
      Tendsto (fun c => ∫ z, error c z ∂(box T).prod (box T)) (𝓝 0) (𝓝 0) := by
  let B : ℝ × ℝ → ℝ := fun z => |z.2-z.1| ^ (-(1/2):ℝ) + (T+1)
  have hi : Integrable (fun z : ℝ × ℝ => |z.2-z.1| ^ (-(1/2):ℝ)) ((box T).prod (box T)) := by
    have hk := (kernel_integrable (b := -(1/2)) (u := T) (v := T) (T := T)
      (by norm_num) (by norm_num) le_rfl (by linarith) le_rfl hT).const_mul 2
    apply hk.congr
    refine Eventually.of_forall fun z => ?_
    dsimp [kern]
    ring
  have hBi : Integrable B ((box T).prod (box T)) := hi.add (integrable_const _)
  have hB (c : ℝ) (hc : |c| < 1/2) : ∀ᵐ z ∂(box T).prod (box T), ‖error c z‖ ≤ B z := by
    filter_upwards [ae_dist (T := T)] with z hz
    simpa [B, error, Real.norm_eq_abs] using error_bound hc hz.1 hz.2
  refine ⟨fun c hc => hBi.mono' (error_meas c).aestronglyMeasurable (hB c hc), ?_⟩
  have h0 : (∫ _z : ℝ × ℝ, (0:ℝ) ∂(box T).prod (box T)) = 0 := by simp
  conv_rhs => rw [← h0]
  apply tendsto_integral_filter_of_dominated_convergence B
  · exact Eventually.of_forall fun c => (error_meas c).aestronglyMeasurable
  · exact ((continuous_abs.continuousAt (x := (0 : ℝ))).eventually_lt_const (by norm_num : |(0:ℝ)| < 1/2)).mono hB
  · exact hBi
  · filter_upwards [ae_dist (T := T)] with z hz
    have hc : Continuous (fun c : ℝ => error c z) :=
      ((Real.continuous_const_rpow hz.1.ne').sub continuous_const).abs
    simpa [error] using (hc.continuousAt (x := (0:ℝ))).tendsto

lemma density_prod {ι X : Type} [Fintype ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] (g : ι → X → ℝ)
    (hi : ∀ i, Integrable (g i) (μ i)) (hg : ∀ i x, 0 ≤ g i x) :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (g i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, g i (x i))) := by
  let (i : ι) : IsFiniteMeasure ((μ i).withDensity fun x => ENNReal.ofReal (g i x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hg i))]
    exact ENNReal.ofReal_lt_top
  apply Measure.pi_eq
  intro s hs
  have hj (i : ι) : Integrable (g i) ((μ i).restrict (s i)) := (hi i).restrict
  have hk := Integrable.fintype_prod hj
  rw [withDensity_apply _ (MeasurableSet.pi countable_univ (fun i _ => hs i)), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hg i (x i)),
    integral_fintype_prod_eq_prod]
  simp_rw [withDensity_apply _ (hs _), ← ofReal_integral_eq_lintegral_ofReal (hj _) (Eventually.of_forall (hg _))]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hg i))

lemma joint {ι X Y Z : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] {i j : ι} (hij : i ≠ j)
    {A : X → Y} {B : X → Z} (ha : Measurable A) (hb : Measurable B) :
    Measure.map (fun x : ι → X => (A (x i), B (x j))) (Measure.pi μ) =
      (∏ k ∈ (Finset.univ.erase i).erase j, μ k univ) • ((μ i).map A).prod ((μ j).map B) := by
  have hm : Measurable (fun x : ι → X => (A (x i), B (x j))) :=
    (ha.comp (measurable_pi_apply i)).prodMk (hb.comp (measurable_pi_apply j))
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht), Measure.smul_apply, Measure.prod_prod,
    Measure.map_apply ha hs, Measure.map_apply hb ht]
  let S : ι → Set X := fun k => if k = i then A ⁻¹' s else if k = j then B ⁻¹' t else univ
  have hpre : (fun x : ι → X => (A (x i), B (x j))) ⁻¹' (s ×ˢ t) = univ.pi S := by
    ext x
    simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, forall_const]
    constructor
    · rintro ⟨hi,hj⟩ k
      by_cases hki : k = i
      · subst k; simpa [S] using hi
      · by_cases hkj : k = j
        · subst k; simpa [S, hij.symm] using hj
        · simp [S, hki, hkj]
    · intro h
      exact ⟨by simpa [S] using h i, by simpa [S, hij.symm] using h j⟩
  rw [hpre, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [S, if_pos rfl, if_neg hij.symm, if_true, smul_eq_mul, mul_assoc, mul_comm (μ j (B ⁻¹' t))]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]

noncomputable def constant (n : ℕ) (T : ℝ) : ℝ≥0∞ :=
    let D := ENNReal.ofReal (2*T)
    max 1 (D * box T univ) ^ n * (D*D)

lemma constant_top (n : ℕ) (T : ℝ) : constant n T ≠ ∞ := by unfold constant; finiteness

lemma joint_le {n : ℕ} (μ : Fin n → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] (T : ℝ)
    (hf : ∀ i, (μ i).map Prod.fst ≤ ENNReal.ofReal (2*T) • box T)
    (hs : ∀ i, (μ i).map Prod.snd ≤ ENNReal.ofReal (2*T) • box T)
    {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi μ).map (fun x : Fin n → ℝ × ℝ => ((x j).2,(x i).1)) ≤ constant n T • (box T).prod (box T) := by
  let D := ENNReal.ofReal (2*T)
  let : IsFiniteMeasure (D • box T) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; dsimp [D]; finiteness⟩
  have hprod : (D • box T).prod (D • box T) = (D*D) • (box T).prod (box T) := by
    apply Measure.ext_prod
    intro s t _ _
    simp only [Measure.prod_prod, Measure.smul_apply, smul_eq_mul]
    ac_rfl
  rw [joint μ hij.symm measurable_snd measurable_fst]
  have hu (k : Fin n) : μ k univ ≤ max 1 (D * box T univ) := by
    have h := hf k univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, Measure.smul_apply, smul_eq_mul] at h
    exact h.trans (le_max_right _ _)
  have hp : (∏ k ∈ (Finset.univ.erase j).erase i, μ k univ) ≤ max 1 (D * box T univ)^n := by
    calc
      _ ≤ ∏ _k ∈ (Finset.univ.erase j).erase i, max 1 (D * box T univ) :=
        Finset.prod_le_prod' fun k _ => hu k
      _ ≤ ∏ _k : Fin n, max 1 (D * box T univ) :=
        Finset.prod_le_prod_of_subset_of_one_le' (by simp) (fun _ _ _ => le_max_left _ _)
      _ = _ := by simp
  calc
    _ ≤ (∏ k ∈ (Finset.univ.erase j).erase i, μ k univ) • (D • box T).prod (D • box T) := by
      gcongr <;> first | exact hs j | exact hf i
    _ ≤ _ := by
      rw [hprod, smul_smul, constant]
      gcongr

lemma prod_error {ι : Type} [Fintype ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    |(∏ i, z i)-1| ≤ ∑ i, |z i ^ Fintype.card ι - 1| := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
    have hl : z i ^ Fintype.card ι ≤ ∏ k, z k := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hz i) hi
    have hu : (∏ k, z k) ≤ z j ^ Fintype.card ι := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun k _ => hz k) hj
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (z i ^ Fintype.card ι - 1),
        Finset.single_le_sum (f := fun k => |z k ^ Fintype.card ι - 1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)],
      by linarith [le_abs_self (z j ^ Fintype.card ι - 1),
        Finset.single_le_sum (f := fun k => |z k ^ Fintype.card ι - 1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)]⟩

noncomputable def ap {n : ℕ} (a : ℝ) (x : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, |(x i).1-(x ((finRotate n).symm i)).2| ^ a

lemma perturb {n : ℕ} (μ : Measure (Fin n → ℝ × ℝ)) [IsFiniteMeasure μ]
    (a T : ℝ) (hg : ∀ i : Fin n,
      μ.map (fun x => ((x ((finRotate n).symm i)).2, (x i).1)) ≤ constant n T • (box T).prod (box T))
    (hi : Integrable (error (a*n)) ((box T).prod (box T))) :
    |(∫ x, ap a x ∂μ) - (μ univ).toReal| ≤
      n * ((constant n T).toReal * (∫ z, error (a*n) z ∂(box T).prod (box T))) := by
  let proj (i : Fin n) (x : Fin n → ℝ × ℝ) := ((x ((finRotate n).symm i)).2, (x i).1)
  have hp (x : Fin n → ℝ × ℝ) : |ap a x - 1| ≤ ∑ i : Fin n, error (a*n) (proj i x) := by
    have h := prod_error (fun i : Fin n => |(proj i x).2-(proj i x).1| ^ a)
      (fun i => Real.rpow_nonneg (abs_nonneg _) _)
    simpa only [ap, error, proj, Fintype.card_fin, Real.rpow_mul_natCast (abs_nonneg _)] using h
  have hmeas (i : Fin n) : Measurable (proj i) := by dsimp [proj]; fun_prop
  have he (i : Fin n) : Integrable (fun x => error (a*n) (proj i x)) μ :=
    ((hi.smul_measure (constant_top n T)).mono_measure (hg i)).comp_measurable (hmeas i)
  have hsum : Integrable (fun x => ∑ i : Fin n, error (a*n) (proj i x)) μ :=
    integrable_finsetSum _ (fun i _ => he i)
  have hd : Integrable (fun x => ap a x - 1) μ := by
    apply hsum.mono' ?_ (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hp x)
    apply Measurable.aestronglyMeasurable
    unfold ap
    fun_prop
  have hA : Integrable (ap a) μ := (hd.add (integrable_const (1:ℝ))).congr
    (Eventually.of_forall fun x => sub_add_cancel (ap a x) 1)
  rw [← show (∫ _x, (1:ℝ) ∂μ) = (μ univ).toReal by simp [measureReal_def], ← integral_sub hA (integrable_const _)]
  calc
    _ ≤ ∫ x, |ap a x - 1| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ∑ i : Fin n, error (a*n) (proj i x) ∂μ := integral_mono hd.abs hsum hp
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ => he i)]
      calc
        _ ≤ ∑ _i : Fin n, (constant n T).toReal * (∫ z, error (a*n) z ∂(box T).prod (box T)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← integral_map (hmeas i).aemeasurable (error_meas _).aestronglyMeasurable]
          calc
            _ ≤ ∫ z, error (a*n) z ∂(constant n T • (box T).prod (box T)) :=
              integral_mono_measure (hg i) (Eventually.of_forall fun _ => abs_nonneg _)
                (hi.smul_measure (constant_top n T))
            _ = _ := by rw [integral_smul_measure, smul_eq_mul]
        _ = _ := by simp

def idx {n : ℕ} (i : Fin n) (j : Fin 2) : Fin (n*2) := finProdFinEquiv (i,j)
lemma idx_val {n : ℕ} (i : Fin n) (j : Fin 2) : (idx i j).val = j.val + 2 * i.val := rfl

def unpack (n : ℕ) : (Fin n → ℝ × ℝ) ≃ᵐ (Fin (n*2) → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin n => (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)).trans
    ((MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n*2) => ℝ) finProdFinEquiv))

lemma unpack_idx {n : ℕ} (x : Fin n → ℝ × ℝ) (i : Fin n) (j : Fin 2) :
    unpack n x (idx i j) = if j = 0 then (x i).1 else (x i).2 := by
  rw [unpack, MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply, idx,
    MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.curry_symm_apply]
  fin_cases j <;> rfl

lemma prod_idx {n : ℕ} {M : Type} [CommMonoid M] (w : Fin (n*2) → M) :
    ∏ i, w i = ∏ i : Fin n, w (idx i 0) * w (idx i 1) := by
  calc
    _ = ∏ k : Fin n × Fin 2, w (finProdFinEquiv k) := by
      exact (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.prod_prod_type]; simp only [Fin.prod_univ_two, idx]

lemma unpack_pres {n : ℕ} (t : Fin (n*2) → ℝ) :
    MeasurePreserving (unpack n) (Measure.pi fun i => (box (t (idx i 0))).prod (box (t (idx i 1))))
      (volume.restrict (univ.pi (fun i => Icc 0 (t i)))) := by
  change MeasurePreserving _ _ ((Measure.pi fun _ => (volume : Measure ℝ)).restrict _)
  rw [Measure.restrict_pi_pi]
  refine ⟨(unpack n).measurable, (Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply (unpack n).measurable (MeasurableSet.pi countable_univ (fun i _ => hs i))]
  have hpre : unpack n ⁻¹' (univ.pi s) =
      univ.pi (fun i => s (idx i 0) ×ˢ s (idx i 1)) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_prod]
    constructor
    · intro h i
      simpa [unpack_idx] using And.intro (h (idx i 0)) (h (idx i 1))
    · intro h j
      obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
      change unpack n x (idx i k) ∈ s (idx i k)
      fin_cases k
      · simpa [unpack_idx] using (h i).1
      · simpa [unpack_idx] using (h i).2
  rw [hpre, Measure.pi_pi, prod_idx]
  simp only [Measure.prod_prod, box]

lemma pred_right {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : (finRotate (n*2)).symm (idx i 1) = idx i 0 := by
  apply (finRotate _).injective
  rw [Equiv.apply_symm_apply, finRotate_apply]
  apply Fin.ext
  rw [Fin.val_add, idx_val, idx_val]
  simp only [Fin.val_one', Fin.val_zero, zero_add, Nat.mod_eq_of_lt (show 1 < n*2 by omega),
    Nat.mod_eq_of_lt (show 1 < 2 by norm_num)]
  have hi := i.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

lemma prev_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : (finRotate n).symm i ≠ i := by
  intro h
  have hh := congrArg (finRotate n) h
  rw [Equiv.apply_symm_apply, finRotate_apply] at hh
  have hh := congrArg Fin.val hh
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at hh
  change i.val = (i.val + 1) % n at hh
  have hi := i.isLt
  by_cases hlt : i.val+1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hh; omega
  · have he : i.val+1 = n := by omega
    rw [he, Nat.mod_self] at hh
    omega

lemma pred_left {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate (n*2)).symm (idx i 0) = idx ((finRotate n).symm i) 1 := by
  let j := (finRotate n).symm i
  have hh := congrArg Fin.val ((finRotate n).apply_symm_apply i)
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at hh
  change (j.val + 1) % n = i.val at hh
  apply (finRotate _).injective
  rw [Equiv.apply_symm_apply, finRotate_apply]
  apply Fin.ext
  rw [Fin.val_add, idx_val, idx_val]
  simp only [Fin.val_one', Fin.val_zero, zero_add, Nat.mod_eq_of_lt (show 1 < n*2 by omega),
    Nat.mod_eq_of_lt (show 1 < 2 by norm_num)]
  change 2*i.val = (1 + 2*j.val + 1) % (n*2)
  have hj := j.isLt
  by_cases hlt : j.val+1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hh
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : j.val+1 = n := by omega
    rw [he, Nat.mod_self] at hh
    rw [show 1+2*j.val+1 = n*2 by omega, Nat.mod_self]
    omega

lemma pred_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    ((finRotate m).symm i).val = (i.val + m - 1) % m := by
  let j := (finRotate m).symm i
  have h := congrArg Fin.val ((finRotate m).apply_symm_apply i)
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)] at h
  change (j.val + 1) % m = i.val at h
  change j.val = (i.val + m - 1) % m
  have hj := j.isLt
  by_cases hh : j.val + 1 < m
  · rw [Nat.mod_eq_of_lt hh] at h
    rw [show i.val + m - 1 = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rw [show j.val + 1 = m by omega, Nat.mod_self] at h
    rw [← h, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

lemma integrand_fin {m : ℕ} (hm : 2 ≤ m) (a b : ℝ) (x : Fin m → ℝ) :
    integrand m a b x = ∏ i : Fin m, |x i - x ((finRotate m).symm i)| ^ (if i.val % 2 = 0 then a else b) := by
  unfold integrand
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [coord, dif_pos i.isLt, ← pred_val hm, dif_pos (Fin.isLt ((finRotate m).symm i))]

lemma parity0 {n : ℕ} (i : Fin n) : (idx i 0).val % 2 = 0 := by
  rw [idx_val]
  change (0 + 2*i.val) % 2 = 0
  omega

lemma parity1 {n : ℕ} (i : Fin n) : ¬ (idx i 1).val % 2 = 0 := by
  rw [idx_val]
  change ¬ (1 + 2*i.val) % 2 = 0
  omega

lemma C_form {n : ℕ} (t : Fin (n*2) → ℝ) :
    C t = ∏ i : Fin n, 2 * min (t (idx i 0)) (t (idx i 1)) := by
  unfold C
  rw [show n*2/2 = n by omega, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  have h0 : (idx i 0).val = 2*i.val := by simp [idx_val]
  have h1 : (idx i 1).val = 2*i.val+1 := by simp [idx_val, Nat.add_comm]
  rw [← h1, ← h0]
  simp only [coord, dif_pos (idx i 0).isLt, dif_pos (idx i 1).isLt]
  rcases le_total (t (idx i 0)) (t (idx i 1)) with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring

lemma normalized_f {n : ℕ} (hn : 2 ≤ n) (t : Fin (n*2) → ℝ) (a b : ℝ) :
    (b+1)^n * f (n*2) a b t = ∫ x, (∏ i, kern b (x i)) * ap a x
      ∂Measure.pi (fun i => (box (t (idx i 0))).prod (box (t (idx i 1)))) := by
  rw [f, ← (unpack_pres t).integral_comp (unpack n).measurableEmbedding, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integrand_fin (by omega), prod_idx]
  simp only [pred_left hn, pred_right hn, if_pos (parity0 _), if_neg (parity1 _),
    unpack_idx, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  simp only [ap, kern, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma integral_density {n : ℕ} (b a : ℝ) (hb : -1 < b) (μ : Measure (Fin n → ℝ × ℝ)) :
    ∫ x, ap a x ∂μ.withDensity (fun x => ENNReal.ofReal (∏ i, kern b (x i))) =
      ∫ x, (∏ i, kern b (x i)) * ap a x ∂μ := by
  have hm : Measurable (fun x : Fin n → ℝ × ℝ => ∏ i, kern b (x i)) := by unfold kern; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => kern_nonneg hb (x i)), smul_eq_mul]

lemma normalized_error {n : ℕ} (hn : 2 ≤ n) (t : Fin (n*2) → ℝ) (ht : ∀ i, 0 < t i)
    {T : ℝ} (hT : 1 ≤ T) (htT : ∀ i, t i ≤ T) (a b : ℝ) (hb : -1 < b) (hb' : b ≤ 0) (ha : |a*n| < 1/2) :
      |(b+1)^n * f (n*2) a b t - (∏ i : Fin n, ∫ x, row b (t (idx i 1)) x ∂box (t (idx i 0)))| ≤
        n * ((constant n T).toReal * (∫ z, error (a*n) z ∂(box T).prod (box T))) := by
  let u (i : Fin n) := t (idx i 0)
  let v (i : Fin n) := t (idx i 1)
  let μ (i : Fin n) := pair b (u i) (v i)
  let η (i : Fin n) := (box (u i)).prod (box (v i))
  let (i : Fin n) : IsFiniteMeasure (η i) := inferInstanceAs (IsFiniteMeasure ((box (u i)).prod (box (v i))))
  have hk (i : Fin n) : Integrable (kern b) (η i) :=
    kernel_integrable hb hb' (htT _) (ht _).le (htT _) hT
  have hmass (i : Fin n) : μ i univ = ENNReal.ofReal (∫ x, row b (v i) x ∂box (u i)) := mass_eval hb (hk i)
  let (i : Fin n) : IsFiniteMeasure (μ i) := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hM : ((Measure.pi μ) univ).toReal = ∏ i : Fin n, ∫ x, row b (v i) x ∂box (u i) := by
    rw [Measure.pi_univ, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [hmass, ENNReal.toReal_ofReal]
    exact integral_nonneg fun x => integral_nonneg (fun y => kern_nonneg hb (x,y))
  have hN : (b+1)^n * f (n*2) a b t = ∫ x, ap a x ∂Measure.pi μ := by
    rw [normalized_f hn t]
    have hd : Measure.pi μ = (Measure.pi η).withDensity (fun x => ENNReal.ofReal (∏ i, kern b (x i))) :=
      density_prod η (fun _ => kern b) hk (fun _ => kern_nonneg hb)
    rw [hd, integral_density b a hb]
  rw [hN, ← hM]
  refine perturb (Measure.pi μ) a T (fun i => ?_) ((error_results hT).1 _ ha)
  apply joint_le μ T (fun i => pair_fst hb hb' (htT _) (ht _).le (htT _) hT)
    (fun i => pair_snd hb hb' (ht _).le (htT _) (htT _) hT)
  exact (prev_ne hn i).symm

set_option maxHeartbeats 1500000 in
lemma finish {n : ℕ} (hn : 2 ≤ n) (t : Fin (n*2) → ℝ) (ht : ∀ i, 0 < t i) :
    Tendsto (fun p : ℝ × ℝ => (p.2 + 1)^n * f (n*2) p.1 p.2 t)
      (𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))) (𝓝 (C t)) := by
  let T := 1 + ∑ i, t i
  have hT : 1 ≤ T := by
    dsimp [T]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (ht i).le))
  have htT (i : Fin (n*2)) : t i ≤ T := by
    have ht' := Finset.single_le_sum (f := t) (fun i _ => (ht i).le) (Finset.mem_univ i)
    dsimp [T]
    linarith
  let L := 𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0:ℝ),(-1:ℝ))
  have ha : Tendsto Prod.fst L (𝓝 (0:ℝ)) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto Prod.snd L (𝓝 (-1:ℝ)) := continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb0 : ∀ᶠ p : ℝ × ℝ in L, -1 < p.2 := self_mem_nhdsWithin
  have hb1 : ∀ᶠ p : ℝ × ℝ in L, p.2 < 0 := hb.eventually_lt_const (by norm_num)
  have hb' : Tendsto Prod.snd L (𝓝[>] (-1:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hb,hb0⟩
  have ha' : Tendsto (fun p : ℝ × ℝ => p.1*n) L (𝓝 (0:ℝ)) := by simpa using ha.mul_const (n:ℝ)
  have ha0 : ∀ᶠ p : ℝ × ℝ in L, |p.1*n| < 1/2 := ha'.abs.eventually_lt_const (by norm_num)
  let M (p : ℝ × ℝ) := ∏ i : Fin n, ∫ x, row p.2 (t (idx i 1)) x ∂box (t (idx i 0))
  have hM : Tendsto M L (𝓝 (C t)) := by
    rw [C_form]
    apply tendsto_finsetProd
    intro i _
    exact (mass_lim (ht (idx i 0)) (ht (idx i 1)) (htT _) (htT _) hT).comp hb'
  let N (p : ℝ × ℝ) := (p.2+1)^n * f (n*2) p.1 p.2 t
  have hE : Tendsto (fun p : ℝ × ℝ => (n:ℝ) * ((constant n T).toReal *
      (∫ z, error (p.1*n) z ∂(box T).prod (box T)))) L (𝓝 0) := by
    simpa using ((((error_results hT).2).comp ha').const_mul (constant n T).toReal).const_mul (n:ℝ)
  have hMN : Tendsto (fun p => dist (M p) (N p)) L (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    · exact Eventually.of_forall fun _ => dist_nonneg
    · filter_upwards [hb0, hb1, ha0] with p hp hp' hpa
      rw [dist_comm, Real.dist_eq]
      exact normalized_error hn t ht hT htT p.1 p.2 hp hp'.le hpa
  exact hM.congr_dist hMN

end OMA.Circ

theorem OMA.solution : type_of% @OMA.S_mo_173212.main := by
  intro m hm he
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n * 2 := by
    obtain ⟨n, h⟩ := he
    exact ⟨n, by omega⟩
  rw [show n*2/2 = n by omega]
  exact OMA.Circ.finish (n := n) (by omega)
