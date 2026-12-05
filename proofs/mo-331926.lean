import OMAStatements.S_mo_331926

open MeasureTheory Set Filter
open OMA.S_mo_331926

namespace OMA

abbrev P := E 2

instance : Lattice P := (WithLp.equiv 2 (Fin 2 → ℝ)).lattice

def EU (f : P → ℝ) : Prop :=
  ∀ x r, 0 < r → ∀ m : ℝ, ¬ (∀ᵐ y ∂volume, y ∈ Metric.ball x r → f y ≤ m)

lemma zero_modulus (f : P → ℝ) (h : EU f) : essentialModulus f = 0 := by
  funext p
  apply le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨d, ⟨hd, hball⟩, rfl⟩
  have hh : d ≤ 0 := by
    by_contra! hh
    apply h p.1 d hh (f p.1 + p.2)
    filter_upwards [hball] with y hy hy'
    exact (hy hy').2
  simp [ENNReal.ofReal_eq_zero.mpr hh]

noncomputable def divg (φ : P → P) (x : P) : ℝ :=
  LinearMap.trace ℝ P (fderiv ℝ φ x).toLinearMap

lemma divg_eq (φ : P → P) (x : P) :
    divg φ x = ∑ i : Fin 2, (fderiv ℝ φ x (EuclideanSpace.single i 1)) i := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let b := (Pi.basisFun ℝ (Fin 2)).map e.symm.toLinearEquiv
  rw [divg, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hbi : b i = EuclideanSpace.single i 1 := by
    simp only [b, Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  rw [hbi]
  simp [b, e]

lemma divg_cont (φ : P → P) (hc : ContDiff ℝ 1 φ) : Continuous (divg φ) := by
  have h := hc.continuous_fderiv (by simp)
  simp only [funext (divg_eq φ)]
  exact continuous_finsetSum _ (fun i _ =>
    (EuclideanSpace.proj i).continuous.comp (h.clm_apply continuous_const))

lemma divg_bdd (φ : P → P) (hc : Continuous (divg φ)) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ x, ‖divg φ x‖ ≤ C := by
  have hds : HasCompactSupport (divg φ) := hs.mono' (by
    intro x hx
    apply support_fderiv_subset ℝ (f := φ)
    simp only [Function.mem_support] at hx ⊢
    intro hz
    exact hx (by simp [divg, hz]))
  obtain ⟨C, hC⟩ := ((hds.isCompact_range hc).image continuous_norm).bddAbove
  exact ⟨C, fun x => hC ⟨_, ⟨x, rfl⟩, rfl⟩⟩

lemma box_compact (a b : P) : IsCompact (Icc a b) := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  convert (isCompact_Icc (α := Fin 2 → ℝ) (a := e a) (b := e b)).image e.symm.continuous using 1
  ext y
  constructor
  · intro hy
    exact ⟨e y, hy, e.symm_apply_apply y⟩
  · rintro ⟨w, hw, rfl⟩
    change e (e.symm w) ∈ Icc (e a) (e b)
    simpa only [e.apply_symm_apply] using hw

lemma box_measure (a b : P) (r : ℝ) (hlen : ∀ i, b i - a i = r) :
    volume (Icc a b) = ENNReal.ofReal r ^ 2 := by
  change volume (WithLp.ofLp ⁻¹' Icc a.ofLp b.ofLp) = _
  have hs : MeasurableSet (Icc a.ofLp b.ofLp) := measurableSet_Icc
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hs.nullMeasurableSet, Real.volume_Icc_pi]
  simp [hlen, pow_two]

lemma box_inner (c : P) (r : ℝ) (hr : 0 < r) :
    c ∈ interior (Icc (WithLp.toLp 2 (fun i => c i - r) : P) (WithLp.toLp 2 (fun i => c i + r))) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Metric.ball_mem_nhds c hr)
  intro y hy
  have hd : ‖y - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  constructor <;> intro i
  all_goals
    have hh : |y i - c i| < r := (PiLp.norm_apply_le (y - c) i).trans_lt hd
    have hh' := abs_lt.mp hh
  · change c i - r ≤ y i
    linarith
  · change y i ≤ c i + r
    linarith

lemma divg_box (φ : P → P) (hc : ContDiff ℝ 1 φ) (hb : ∀ x, ‖φ x‖ ≤ 1)
    (a b : P) (hab : a ≤ b) (r : ℝ) (hr : 0 ≤ r) (hlen : ∀ i, b i - a i = r) :
    |∫ x in Icc a b, divg φ x| ≤ 4 * r := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let f (i : Fin 2) (x : P) : ℝ := φ x i
  let D (i : Fin 2) (x : P) : P →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (fderiv ℝ φ x)
  have hf (i : Fin 2) : Continuous (f i) := (EuclideanSpace.proj i).continuous.comp hc.continuous
  have hD (x : P) (i : Fin 2) : HasFDerivAt (f i) (D i x) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x ((hc.differentiable (by simp) x).hasFDerivAt)
  rw [integral_divergence_of_hasFDerivAt_off_countable_of_equiv e (fun _ _ => Iff.rfl)
    (PiLp.volume_preserving_ofLp (Fin 2)) f D ∅ countable_empty a b hab
    (fun i => (hf i).continuousOn) (fun x _ i => hD x i) (divg φ)
    (divg_eq φ) ((divg_cont φ hc).continuousOn.integrableOn_compact (box_compact a b))]
  have bound (i : Fin 2) (v : ℝ) :
      |∫ x in Icc (e a ∘ i.succAbove) (e b ∘ i.succAbove), f i (e.symm (i.insertNth v x))| ≤ r := by
    have hP (y : P) : ‖f i y‖ ≤ 1 := (PiLp.norm_apply_le (φ y) i).trans (hb y)
    have hV : volume (Icc (e a ∘ i.succAbove) (e b ∘ i.succAbove)) = ENNReal.ofReal r := by
      rw [Real.volume_Icc_pi]
      simp [hlen, e]
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ 1 * (volume (Icc (e a ∘ i.succAbove) (e b ∘ i.succAbove))).toReal :=
        norm_setIntegral_le_of_norm_le_const (by rw [hV]; exact ENNReal.ofReal_lt_top) (fun x _ => hP _)
      _ = r := by simp [hV, ENNReal.toReal_ofReal hr]
  calc
    _ ≤ ∑ i : Fin 2, (|∫ x in Icc (e a ∘ i.succAbove) (e b ∘ i.succAbove), f i (e.symm (i.insertNth (e b i) x))| +
        |∫ x in Icc (e a ∘ i.succAbove) (e b ∘ i.succAbove), f i (e.symm (i.insertNth (e a i) x))|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => abs_sub _ _))
    _ ≤ ∑ _i : Fin 2, (r + r) := Finset.sum_le_sum (fun i _ => add_le_add (bound i _) (bound i _))
    _ = _ := by simp; ring

lemma series (u : ℕ → P → ℝ) (hm : ∀ n, Measurable (u n))
    (hp : ∀ n x, 0 ≤ u n x) (hI : ∀ n, Integrable (u n) volume)
    (hS : Summable (fun n => ∫ x, u n x ∂(volume : Measure P))) :
    Integrable (fun x => ∑' n, u n x) volume ∧ (∀ᵐ x ∂(volume : Measure P), Summable (fun n => u n x)) := by
  let U (x : P) : ENNReal := ∑' n, ENNReal.ofReal (u n x)
  have hU : Measurable U := Measurable.tsum (fun n => (hm n).ennreal_ofReal)
  have heq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (u n x) ∂(volume : Measure P)) =
      ENNReal.ofReal (∫ x, u n x ∂(volume : Measure P)) :=
    (ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall (hp n))).symm
  have hfinite : (∫⁻ x, U x ∂(volume : Measure P)) ≠ ⊤ := by
    dsimp only [U]
    rw [lintegral_tsum (fun n => (hm n).ennreal_ofReal.aemeasurable), tsum_congr heq]
    exact hS.tsum_ofReal_ne_top
  have hAE : ∀ᵐ x ∂(volume : Measure P), U x < ⊤ := ae_lt_top hU hfinite
  have hR (x : P) : (U x).toReal = (∑' n, u n x) := by
    dsimp only [U]
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal, hp]
  constructor
  · refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hfinite)
    apply lintegral_mono_ae
    filter_upwards [hAE] with x hx
    rw [← hR x, Real.enorm_eq_ofReal (ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hx.ne]
  · filter_upwards [hAE] with x hx
    simpa only [ENNReal.toReal_ofReal, hp] using ENNReal.summable_toReal hx.ne

lemma mul_bdd (f d : P → ℝ) (hf : Integrable f volume) (hd : Measurable d)
    (C : ℝ) (hC : ∀ x, ‖d x‖ ≤ C) : Integrable (fun x => f x * d x) volume := by
  apply (hf.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.mul hd.aestronglyMeasurable)
  filter_upwards with x
  change ‖f x * d x‖ ≤ C * ‖f x‖
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 1200000 in
lemma sum_mul_bdd (u : ℕ → P → ℝ) (hu : ∀ n, Integrable (u n) volume)
    (hp : ∀ n x, 0 ≤ u n x) (hsum : Summable (fun n => ∫ x, u n x ∂(volume : Measure P)))
    (d : P → ℝ) (hd : Measurable d) (C : ℝ) (hC : ∀ x, ‖d x‖ ≤ C)
    (B : ℕ → ℝ) (hB : Summable B) (hbound : ∀ n, (∫ x, u n x * d x ∂(volume : Measure P)) ≤ B n) :
    (∫ x, (∑' n, u n x) * d x ∂(volume : Measure P)) ≤ ∑' n, B n := by
  let v (n : ℕ) (x : P) := u n x * d x
  have hvi n : Integrable (v n) volume := mul_bdd _ _ (hu n) hd C hC
  have h1 (n : ℕ) : (∫ x, ‖v n x‖ ∂(volume : Measure P)) ≤ C * ∫ x, u n x ∂(volume : Measure P) := by
    rw [← integral_const_mul]
    apply integral_mono (hvi n).norm ((hu n).const_mul C)
    intro x
    dsimp only [v]
    rw [norm_mul, Real.norm_of_nonneg (hp n x), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (hp n x)
  have hvs : Summable (fun n => ∫ x, ‖v n x‖ ∂(volume : Measure P)) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) h1 (hsum.mul_left C)
  have hvsum : Summable (fun n => ∫ x, v n x ∂(volume : Measure P)) :=
    (Summable.of_nonneg_of_le (fun n => norm_nonneg (∫ x, v n x))
      (fun n => norm_integral_le_integral_norm (v n)) hvs).of_norm
  calc
    _ = ∫ x, ∑' n, v n x ∂(volume : Measure P) :=
      integral_congr_ae (Eventually.of_forall (fun x => (tsum_mul_right (f := fun n => u n x)).symm))
    _ = ∑' n, ∫ x, v n x ∂(volume : Measure P) := (integral_tsum_of_summable_integral_norm hvi hvs).symm
    _ ≤ _ := hvsum.tsum_le_tsum hbound hB

lemma spike_unbounded (u : ℕ → P → ℝ) (hu : ∀ n y, 0 ≤ u n y)
    (a b c : ℕ → P) (hcenter : ∀ n, c n ∈ interior (Icc (a n) (b n)))
    (hq : ∀ n y, y ∈ Icc (a n) (b n) → (n : ℝ) + 1 ≤ u n y)
    (hd : ∀ (x : P) (r : ℝ), 0 < r → ∀ k : ℕ, ∃ n ≥ k, c n ∈ Metric.ball x r)
    (hsum : ∀ᵐ y ∂volume, Summable (fun n => u n y)) : EU (fun y => ∑' n, u n y) := by
  intro x r hr m hbound
  obtain ⟨k, hk⟩ := exists_nat_gt m
  obtain ⟨n, hnk, hn⟩ := hd x r hr k
  let U := Metric.ball x r ∩ interior (Icc (a n) (b n))
  have hU : 0 < volume U := (Metric.isOpen_ball.inter isOpen_interior).measure_pos volume ⟨c n, hn, hcenter n⟩
  have hempty : ∀ᵐ y ∂volume, y ∉ U := by
    filter_upwards [hsum, hbound] with y hys hy hyU
    have h1 := ((hq n y (interior_subset hyU.2)).trans (hys.le_tsum n (fun j _ => hu j y))).trans (hy hyU.1)
    have h2 : (k : ℝ) ≤ n := by exact_mod_cast hnk
    linarith
  have hnull := ae_iff.mp hempty
  exact hU.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)

lemma dense_centers (x : P) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ∃ n ≥ k, TopologicalSpace.denseSeq P (Nat.unpair n).1 ∈ Metric.ball x r := by
  have hd : Dense (range (TopologicalSpace.denseSeq P)) := TopologicalSpace.denseRange_denseSeq P
  obtain ⟨y, hy, hy'⟩ := hd.inter_open_nonempty (Metric.ball x r) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨i, rfl⟩ := hy'
  exact ⟨Nat.pair i k, Nat.right_le_pair i k, by simpa using hy⟩

set_option maxHeartbeats 1200000 in
lemma dense_spikes : ∃ f : P → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ EU f ∧ HasBoundedVariation f := by
  classical
  let c (n : ℕ) := TopologicalSpace.denseSeq P (Nat.unpair n).1
  let A (n : ℕ) : ℝ := n + 1
  let q (n : ℕ) : ℝ := (1 / 2) ^ n
  let r (n : ℕ) := q n / A n
  have hA (n : ℕ) : 0 < A n := by dsimp [A]; positivity
  have hr (n : ℕ) : 0 < r n := by dsimp [r, q, A]; positivity
  have hAr (n : ℕ) : A n * r n = q n := by dsimp only [r]; field_simp [(hA n).ne']
  have hr1 (n : ℕ) : r n ≤ 1 := by
    have hqn : q n ≤ 1 := by
      dsimp [q]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    apply (div_le_iff₀ (hA n)).2
    rw [one_mul]
    exact hqn.trans (by simp [A])
  let a (n : ℕ) : P := WithLp.toLp 2 (fun i => c n i - r n)
  let b (n : ℕ) : P := WithLp.toLp 2 (fun i => c n i + r n)
  have hab (n : ℕ) : a n ≤ b n := by
    intro i
    change c n i - r n ≤ c n i + r n
    linarith [hr n]
  have hlen (n : ℕ) (i : Fin 2) : b n i - a n i = 2 * r n := by
    change c n i + r n - (c n i - r n) = _
    ring
  let S (n : ℕ) := Icc (a n) (b n)
  have hK n : IsCompact (S n) := box_compact _ _
  have hS n : MeasurableSet (S n) := (hK n).measurableSet
  let u (n : ℕ) : P → ℝ := (S n).indicator (fun _ => A n)
  have hm (n : ℕ) : Measurable (u n) := measurable_const.indicator (hS n)
  have hp (n : ℕ) (x : P) : 0 ≤ u n x := by
    dsimp only [u]
    by_cases hx : x ∈ S n
    · rw [indicator_of_mem hx]; exact (hA n).le
    · rw [indicator_of_notMem hx]
  have hI (n : ℕ) : Integrable (u n) volume :=
    (integrableOn_const (C := A n) (hK n).measure_lt_top.ne).integrable_indicator (hS n)
  have hq : Summable q := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmass (n : ℕ) : (∫ x, u n x ∂(volume : Measure P)) ≤ 4 * q n := by
    dsimp only [u]
    rw [integral_indicator (hS n), setIntegral_const]
    change (volume (Icc (a n) (b n))).toReal * A n ≤ _
    rw [box_measure _ _ _ (hlen n), ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r n)]
    calc
      _ = (4 * (A n * r n)) * r n := by ring
      _ ≤ _ := by
        rw [hAr n]
        exact mul_le_of_le_one_right (by dsimp [q]; positivity) (hr1 n)
  have hsum : Summable (fun n => ∫ x, u n x ∂(volume : Measure P)) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (hp n)) hmass (hq.mul_left 4)
  obtain ⟨hfI, hfAE⟩ := series u hm hp hI hsum
  refine ⟨fun x => ∑' n, u n x, Measurable.tsum hm, fun x => tsum_nonneg (fun n => hp n x), ?_, ?_⟩
  · apply spike_unbounded u hp a b c (fun n => box_inner (c n) (r n) (hr n)) _ dense_centers hfAE
    intro n y hy
    exact (indicator_of_mem hy (fun _ => A n)).ge
  · refine ⟨hfI.locallyIntegrable, ⟨∑' n, 8 * q n, ?_⟩⟩
    rintro z ⟨φ, hφ, hsupp, hbnd, rfl⟩
    have hc := divg_cont φ hφ
    obtain ⟨C, hC⟩ := divg_bdd φ hc hsupp
    apply sum_mul_bdd u hI hp hsum (divg φ) hc.measurable C hC _ (hq.mul_left 8)
    intro n
    have heq : (fun x => u n x * divg φ x) = (S n).indicator (fun x => A n * divg φ x) := by
      funext x
      dsimp only [u]
      by_cases hx : x ∈ S n <;> simp [hx]
    rw [heq, integral_indicator (hS n), integral_const_mul]
    calc
      _ ≤ A n * (4 * (2 * r n)) := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (divg_box φ hφ hbnd (a n) (b n) (hab n) _ (by positivity) (hlen n))) (hA n).le
      _ = 8 * q n := by rw [← hAr n]; ring

lemma bad (f : P → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) (hu : EU f) :
    ∃ g : P → ℝ, Measurable g ∧ EU g ∧ ¬ LocallyIntegrable g volume := by
  classical
  let K := Metric.closedBall (0 : P) 1
  let S (n : ℕ) := K ∩ {x : P | (n : ℝ) < f x}
  let V (n : ℕ) := (volume (S n)).toReal
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS (n : ℕ) : MeasurableSet (S n) := hK.measurableSet.inter (measurableSet_lt measurable_const hf)
  have hfin (n : ℕ) : volume (S n) ≠ ⊤ := ((measure_mono (inter_subset_left : S n ⊆ K)).trans_lt hK.measure_lt_top).ne
  have hV (n : ℕ) : 0 < V n := by
    apply ENNReal.toReal_pos _ (hfin n)
    intro hz
    apply hu 0 1 zero_lt_one n
    rw [ae_iff]
    apply measure_mono_null _ hz
    intro y hy
    change ¬ (y ∈ Metric.ball (0 : P) 1 → f y ≤ n) at hy
    push Not at hy
    exact ⟨Metric.ball_subset_closedBall hy.1, hy.2⟩
  let w (n : ℕ) : ℝ := (n + 1 : ℝ) / V n
  let u (n : ℕ) : P → ℝ := (S n).indicator (fun _ => w n)
  have hm (n : ℕ) : Measurable (u n) := measurable_const.indicator (hS n)
  have hp (n : ℕ) (x : P) : 0 ≤ u n x := by
    dsimp only [u]
    by_cases hx : x ∈ S n
    · rw [indicator_of_mem hx]; dsimp [w]; positivity
    · rw [indicator_of_notMem hx]
  have hs (x : P) : Summable (fun n => u n x) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (f x)
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    dsimp only [u]
    rw [indicator_of_notMem]
    intro h
    exact (not_lt_of_ge (show f x ≤ (n : ℝ) from hN.le.trans (by exact_mod_cast Nat.le_of_not_lt (by simpa using hn)))) h.2
  let g (x : P) := f x + ∑' n, u n x
  have hfg (x : P) : f x ≤ g x := le_add_of_nonneg_right (tsum_nonneg (fun n => hp n x))
  have hug : EU g := by
    intro x r hr m hb
    apply hu x r hr m
    filter_upwards [hb] with y hy hy'
    exact (hfg y).trans (hy hy')
  have hgm : Measurable g := hf.add (Measurable.tsum hm)
  refine ⟨g, hgm, hug, ?_⟩
  intro hg
  have hgi := hg.integrableOn_isCompact hK
  obtain ⟨n, hn⟩ := exists_nat_gt (∫ x in K, g x)
  have hui : Integrable (u n) volume := (integrableOn_const (C := w n) (hfin n)).integrable_indicator (hS n)
  have huig : Integrable (u n) ((volume : Measure P).restrict K) := hui.mono_measure Measure.restrict_le_self
  have hle : (∫ x in K, u n x) ≤ ∫ x in K, g x := by
    apply integral_mono huig hgi
    intro x
    exact ((hs x).le_tsum n (fun j _ => hp j x)).trans (le_add_of_nonneg_left (hpos x))
  have heq : (∫ x in K, u n x) = n + 1 := by
    dsimp only [u]
    rw [integral_indicator (hS n), Measure.restrict_restrict (hS n),
      inter_eq_left.mpr (inter_subset_left : S n ⊆ K), setIntegral_const]
    change V n * ((n + 1 : ℝ) / V n) = n + 1
    field_simp [(hV n).ne']
  rw [heq] at hle
  linarith

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331926.main) := by
  intro h
  obtain ⟨f, hf, hfp, hfu, hfb⟩ := OMA.dense_spikes
  obtain ⟨g, hg, hgu, hgb⟩ := OMA.bad f hf hfp hfu
  have heq : essentialModulus f = essentialModulus g :=
    (OMA.zero_modulus f hfu).trans (OMA.zero_modulus g hgu).symm
  exact hgb ((h 2 (by norm_num) f g hf.aemeasurable hg.aemeasurable
    (Eventually.of_forall (congrFun heq))).mp hfb).1
