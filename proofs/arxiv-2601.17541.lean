import OMAStatements.S_arxiv_2601_17541

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace OMA.S_arxiv_2601_17541

lemma bounded_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : Integrable f μ := by
  exact (integrable_const C).mono' hf.aestronglyMeasurable h

lemma poisson_parity (r : NNReal) :
    (∫ k, (-1 : ℝ) ^ (k : ℕ) ∂poissonMeasure r) = Real.exp (-(2 * (r : ℝ))) := by
  rw [integral_poissonMeasure r]
  have h := (NormedSpace.expSeries_div_hasSum_exp (-(r : ℝ))).mul_left (Real.exp (-(r : ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  have eq : (fun k : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ)^k / (k.factorial : ℝ)) • (-1 : ℝ)^k) =
      (fun k : ℕ => Real.exp (-(r : ℝ)) * ((-(r : ℝ))^k / (k.factorial : ℝ))) := by
    funext k
    have hk : (-(r : ℝ))^k = (-1 : ℝ)^k * (r : ℝ)^k := by
      rw [← mul_pow, neg_one_mul]
    simp only [smul_eq_mul, hk]
    ring
  rw [eq, h.tsum_eq]
  congr 1
  ring

lemma parity_corr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {rate : NNReal} {N : NNReal → Ω → ℕ} (h : IsSwitchClock μ rate N) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∫ ω, (-1 : ℝ) ^ N u.toNNReal ω * (-1 : ℝ) ^ N v.toNNReal ω ∂μ) =
      Real.exp (-(2 * (rate : ℝ) * |u - v|)) := by
  have aux (s t : NNReal) (hst : s ≤ t) :
      (∫ ω, (-1 : ℝ) ^ N s ω * (-1 : ℝ) ^ N t ω ∂μ) =
        Real.exp (-(2 * (rate : ℝ) * ((t : ℝ) - s))) := by
    calc
      _ = ∫ ω, (-1 : ℝ) ^ (N t ω - N s ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h.2.1] with ω hω
        have hh := Nat.sub_add_cancel (hω.2.1 hst)
        calc
          _ = (-1 : ℝ) ^ (N s ω + ((N t ω - N s ω) + N s ω)) := by rw [hh, pow_add]
          _ = (-1 : ℝ) ^ (N t ω - N s ω + 2 * N s ω) := by congr 1; omega
          _ = _ := by rw [pow_add, pow_mul]; norm_num
      _ = ∫ k, (-1 : ℝ) ^ (k : ℕ) ∂poissonMeasure (rate * (t - s)) := by
        symm
        rw [← (h.2.2.2 s t hst).map_eq, integral_map (h.2.2.2 s t hst).aemeasurable]
        exact Measurable.of_discrete.aestronglyMeasurable
      _ = _ := by rw [poisson_parity, NNReal.coe_mul, NNReal.coe_sub hst]; ring_nf
  rcases le_total u v with huv | hvu
  · simpa only [Real.coe_toNNReal u hu, Real.coe_toNNReal v hv, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] using
      aux u.toNNReal v.toNNReal (Real.toNNReal_le_toNNReal huv)
  · simpa only [mul_comm ((-1 : ℝ) ^ N v.toNNReal _), Real.coe_toNNReal u hu,
      Real.coe_toNNReal v hv, abs_of_nonneg (sub_nonneg.mpr hvu)] using
      aux v.toNNReal u.toNNReal (Real.toNNReal_le_toNNReal hvu)

lemma decay_bound (a : ℝ) (ha : 0 < a) (u t : ℝ) :
    (∫ v in Ioc 0 t, Real.exp (-(a * |u - v|))) ≤ 2 / a := by
  let f := fun v : ℝ => Real.exp (-(a * |u - v|))
  have hL : EqOn f (fun v => Real.exp (-(a * u)) * Real.exp (a * v)) (Iic u) := by
    intro v hv
    dsimp [f]
    rw [abs_of_nonneg (sub_nonneg.mpr hv), ← Real.exp_add]
    congr 1
    ring
  have hR : EqOn f (fun v => Real.exp (a * u) * Real.exp ((-a) * v)) (Ioi u) := by
    intro v hv
    dsimp [f]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hv)), ← Real.exp_add]
    congr 1
    ring
  have iL : IntegrableOn f (Iic u) := by
    apply ((integrableOn_exp_mul_Iic ha u).const_mul (Real.exp (-(a * u)))).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
    exact (hL hv).symm
  have iR : IntegrableOn f (Ioi u) := by
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) u).const_mul (Real.exp (a * u))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (hR hv).symm
  have hi : Integrable f := by simpa [Iic_union_Ioi] using iL.union iR
  calc
    _ ≤ ∫ v, f v := setIntegral_le_integral hi (Eventually.of_forall fun _ => Real.exp_nonneg _)
    _ = (∫ v in Iic u, f v) + (∫ v in Ioi u, f v) := by
      simpa only [compl_Iic] using (integral_add_compl measurableSet_Iic hi).symm
    _ = 2 / a := by
      rw [setIntegral_congr_fun measurableSet_Iic hL, setIntegral_congr_fun measurableSet_Ioi hR,
        integral_const_mul, integral_const_mul, integral_exp_mul_Iic ha,
        integral_exp_mul_Ioi (neg_neg_of_pos ha), neg_mul, neg_div_neg_eq,
        ← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
      norm_num [← add_div] <;> ring

lemma square_fubini {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) (ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : Ω → A → ℝ) (hf : Measurable (Function.uncurry f)) (hb : ∀ ω u, ‖f ω u‖ ≤ 1) :
    let J := fun ω => ∫ u, f ω u ∂ν
    Measurable J ∧ Integrable (fun ω => (J ω)^2) μ ∧
    (∫ ω, (J ω)^2 ∂μ) = ∫ u, ∫ v, ∫ ω, f ω u * f ω v ∂μ ∂ν ∂ν := by
  dsimp only
  let J := fun ω => ∫ u, f ω u ∂ν
  have hJ : Measurable J := hf.stronglyMeasurable.integral_prod_right.measurable
  have hJb (ω : Ω) : ‖J ω‖ ≤ ν.real univ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg (f ω u))
      (integrable_const (1 : ℝ)) (Eventually.of_forall (hb ω))
  have hJ2 : Integrable (fun ω => (J ω)^2) μ := by
    refine bounded_integrable (hJ.pow_const 2) ((ν.real univ)^2) (Eventually.of_forall fun ω => ?_)
    rw [norm_pow]
    gcongr
    exact hJb ω
  refine ⟨hJ, hJ2, ?_⟩
  have h₁ : Integrable (Function.uncurry fun ω u => f ω u * J ω) (μ.prod ν) := by
    refine bounded_integrable (hf.mul (hJ.comp measurable_fst)) (ν.real univ) (Eventually.of_forall fun p => ?_)
    change ‖f p.1 p.2 * J p.1‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hb _ _) (hJb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₂ (u : A) : Integrable (Function.uncurry fun ω v => f ω u * f ω v) (μ.prod ν) := by
    have hu : Measurable (fun ω => f ω u) := hf.comp (measurable_id.prodMk measurable_const)
    refine bounded_integrable ((hu.comp measurable_fst).mul hf) 1 (Eventually.of_forall fun p => ?_)
    change ‖f p.1 u * f p.1 p.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_one₀ (hb _ _) (norm_nonneg _) (hb _ _)
  calc
    _ = ∫ ω, ∫ u, f ω u * J ω ∂ν ∂μ := by
      congr with ω
      rw [integral_mul_const, ← pow_two]
    _ = ∫ u, ∫ ω, f ω u * J ω ∂μ ∂ν := integral_integral_swap h₁
    _ = _ := by
      congr with u
      rw [← integral_integral_swap (h₂ u)]
      congr with ω
      rw [integral_const_mul]

noncomputable def weight (c t u : ℝ) := Real.exp (-(c * max (t - u) 0))

lemma weight_le_one {c : ℝ} (hc : 0 < c) (t u : ℝ) : weight c t u ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (mul_nonneg hc.le (le_max_right _ _))

lemma weight_bound {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (∫ u in Ioc 0 t, weight c t u) ≤ 1 / c := by
  have e : EqOn (weight c t) (fun u => Real.exp (-(c * t)) * Real.exp (c * u)) (Iic t) := by
    intro u hu
    dsimp [weight]
    rw [max_eq_left (sub_nonneg.mpr hu), ← Real.exp_add]
    congr 1
    ring
  have hi : IntegrableOn (weight c t) (Iic t) := by
    apply ((integrableOn_exp_mul_Iic hc t).const_mul (Real.exp (-(c * t)))).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
    exact (e hv).symm
  calc
    _ ≤ ∫ u in Iic t, weight c t u := setIntegral_mono_set hi
      (Eventually.of_forall fun _ => Real.exp_nonneg _) (Eventually.of_forall fun _ h => h.2)
    _ = _ := by
      rw [setIntegral_congr_fun measurableSet_Iic e, integral_const_mul, integral_exp_mul_Iic hc,
        ← mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

noncomputable def noise {Ω : Type*} [MeasurableSpace Ω] (c t : ℝ)
    (N : NNReal → Ω → ℕ) (ω : Ω) : ℝ :=
  c / 2 * ∫ u in Ioc 0 t, weight c t u * (-1 : ℝ)^N u.toNNReal ω

set_option maxHeartbeats 1000000 in
lemma noise_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : NNReal} {N : NNReal → Ω → ℕ} (h : IsSwitchClock μ r N) (hr : 0 < r)
    {c t : ℝ} (hc : 0 < c) :
    Integrable (fun ω => (noise c t N ω)^2) μ ∧
      (∫ ω, (noise c t N ω)^2 ∂μ) ≤ c / (4 * (r : ℝ)) := by
  let ν := volume.restrict (Ioc (0 : ℝ) t)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let f := fun (ω : Ω) (u : ℝ) => weight c t u * (-1 : ℝ)^N u.toNNReal ω
  have hw : Measurable (weight c t) := by unfold weight; fun_prop
  have hw0 (u : ℝ) : 0 ≤ weight c t u := Real.exp_nonneg _
  have hfm : Measurable (Function.uncurry f) :=
    (hw.comp measurable_snd).mul ((Measurable.of_discrete : Measurable (fun k : ℕ => (-1 : ℝ)^k)).comp
      (h.1.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)))
  have hb (ω : Ω) (u : ℝ) : ‖f ω u‖ ≤ 1 := by
    simp only [f, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    rw [Real.norm_of_nonneg (hw0 u)]
    exact weight_le_one hc t u
  obtain ⟨_, hi, he⟩ := square_fubini μ ν f hfm hb
  have hR : 0 < (r : ℝ) := by exact_mod_cast hr
  let D := fun u v : ℝ => Real.exp (-(2 * (r : ℝ) * |u - v|))
  have hD (u : ℝ) : Measurable (D u) := by dsimp [D]; fun_prop
  have hD0 (u v : ℝ) : 0 ≤ D u v := Real.exp_nonneg _
  have hD1 (u v : ℝ) : ‖D u v‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hD0 u v)]
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg (by positivity) (abs_nonneg _))
  have hcorr (u v : ℝ) (hu : u ∈ Ioc 0 t) (hv : v ∈ Ioc 0 t) :
      (∫ ω, f ω u * f ω v ∂μ) = (weight c t u * weight c t v) * D u v := by
    dsimp only [D]
    rw [← parity_corr h u v hu.1.le hv.1.le, ← integral_const_mul]
    congr with ω
    simp only [f]
    ring
  have heq : (∫ u, ∫ v, ∫ ω, f ω u * f ω v ∂μ ∂ν ∂ν) =
      ∫ u, weight c t u * (∫ v, weight c t v * D u v ∂ν) ∂ν := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    exact (hcorr u v hu hv).trans (mul_assoc _ _ _)
  have ha (u : ℝ) : (∫ v, weight c t v * D u v ∂ν) ≤ 1 / (r : ℝ) := by
    have hDint : Integrable (D u) ν := bounded_integrable (hD u) 1 (Eventually.of_forall (hD1 u))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (hw0 v) (hD0 u v)) hDint
      (Eventually.of_forall fun v => mul_le_of_le_one_left (hD0 u v) (weight_le_one hc t v))).trans ?_
    have hbnd := decay_bound (2 * (r : ℝ)) (by positivity) u t
    have ee : (2 : ℝ) / (2 * (r : ℝ)) = 1 / (r : ℝ) := by field_simp
    rw [ee] at hbnd
    exact hbnd
  have hbound : (∫ ω, (∫ u, f ω u ∂ν)^2 ∂μ) ≤ (1 / c) * (1 / (r : ℝ)) := by
    rw [he, heq]
    have hwint := bounded_integrable (μ := ν) hw 1 (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (hw0 u)]; exact weight_le_one hc t u)
    calc
      _ ≤ ∫ u, weight c t u * (1 / (r : ℝ)) ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun u => ?_) (hwint.mul_const _)
          (Eventually.of_forall fun u => mul_le_mul_of_nonneg_left (ha u) (hw0 u))
        exact mul_nonneg (hw0 u) (integral_nonneg fun v => mul_nonneg (hw0 v) (hD0 u v))
      _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (weight_bound hc t) (by positivity)
  simp only [noise, mul_pow]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)).trans_eq
  field_simp
  norm_num

lemma sign_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → ℝ}
    (h : HasLaw S ((1 / 2 : ENNReal) • Measure.dirac (1 : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac (-1 : ℝ)) μ) : ∀ᵐ ω ∂μ, |S ω| = 1 := by
  let A : Set ℝ := {x | ¬ |x| = 1}
  have hm : MeasurableSet A := ((measurableSet_singleton (1 : ℝ)).preimage continuous_abs.measurable).compl
  rw [ae_iff]
  change μ (S ⁻¹' A) = 0
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable hm, h.map_eq]
  simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hm, A]

lemma position_eq_noise {Ω : Type*} [MeasurableSpace Ω] (x c t : ℝ) (ht : 0 < t)
    (N : NNReal → Ω → ℕ) (S : Ω → ℝ) (ω : Ω) :
    position x c N S t ω - 1 / 2 = (x - 1 / 2) * Real.exp (-(c * t)) + S ω * noise c t N ω := by
  rw [position, intervalIntegral.integral_of_le ht.le, noise]
  have eq : (∫ u in Ioc 0 t, Real.exp (-(c * (t - u))) * (S ω * (-1 : ℝ)^N u.toNNReal ω)) =
      S ω * ∫ u in Ioc 0 t, weight c t u * (-1 : ℝ)^N u.toNNReal ω := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp only [weight, max_eq_left (sub_nonneg.mpr hu.2)]
    ring
  rw [eq]
  ring

end OMA.S_arxiv_2601_17541

open OMA.S_arxiv_2601_17541

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_17541.main := by
  intro x hx
  refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
  intro Ω _ μ _ c r N S hc hr hct hrt hscale hN hS hind t ht
  have hnoise n := noise_bound (hN n) (hr n) (hc n) (t := t)
  have hlim : Tendsto (fun n => c n / (4 * (r n : ℝ))) atTop (𝓝 0) := by
    have hcinv := tendsto_inv_atTop_zero.comp hct
    have haux := (hcinv.div hscale (by norm_num : (1 : ℝ) ≠ 0)).div_const (4 : ℝ)
    simp only [zero_div] at haux
    apply haux.congr
    intro n
    dsimp
    have hcn := (hc n).ne'
    have hrn : (r n : ℝ) ≠ 0 := by exact_mod_cast (hr n).ne'
    field_simp
  let d := fun n => (x - 1 / 2) * Real.exp (-(c n * t))
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hct.atTop_mul_const ht))
    simpa [d] using h.const_mul (x - 1 / 2)
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let δ := (ε / 2)^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdε : ∀ᶠ n in atTop, |d n| < ε / 2 := by
    simpa only [Real.norm_eq_abs, sub_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hd |>.eventually_lt_const (show 0 < ε / 2 by positivity))
  have hupper : Tendsto (fun n => (c n / (4 * (r n : ℝ))) / δ) atTop (𝓝 0) := by
    simpa using hlim.div_const δ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hdε] with n hn
  have hsub : {ω | ε ≤ dist (position x (c n) (N n) (S n) t ω) (1 / 2)} ≤ᵐ[μ]
      {ω | δ ≤ (noise (c n) t (N n) ω)^2} := by
    filter_upwards [sign_abs (hS n)] with ω hω
    intro hw
    change ε ≤ dist _ _ at hw
    rw [Real.dist_eq, position_eq_noise x (c n) t ht] at hw
    have hh : ε ≤ |d n| + |S n ω * noise (c n) t (N n) ω| := hw.trans (abs_add_le _ _)
    rw [abs_mul (S n ω), hω, one_mul] at hh
    have hhalf : ε / 2 ≤ |noise (c n) t (N n) ω| := by linarith
    change δ ≤ _
    rw [← sq_abs (noise (c n) t (N n) ω)]
    dsimp [δ]
    gcongr
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  apply (le_div_iff₀ hδ).mpr
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) (hnoise n).1 δ).trans (hnoise n).2
