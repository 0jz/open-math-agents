import OMAStatements.S_mo_184217

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace OMA.S_mo_184217

lemma lower_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} {f : ℝ → ℝ}
    (hs : μ (Icc a b) = 1) (hf : Measurable f)
    (hp : ∀ x ∈ Icc a b, 0 < f x)
    (hd : μ = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))) :
    a < b ∧ (∀ x > a, 0 < cdf μ x) ∧
      (∀ ε > 0, ∃ t ∈ Ioc a b, cdf μ t / f t < ε) := by
  classical
  have hsing : μ {a} = 0 := by
    rw [hd]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  have hab : a < b := by
    by_contra! hn
    have hz : μ (Icc a b) ≤ μ {a} := measure_mono (fun x hx => by
      have hx' := mem_Icc.mp hx
      simpa using le_antisymm (hx'.2.trans hn) hx'.1)
    rw [hs, hsing] at hz
    exact (not_le_of_gt zero_lt_one) hz
  have hae : ∀ᵐ x ∂μ, x ∈ Icc a b := by
    apply ae_iff.mpr
    change μ (Icc a b)ᶜ = 0
    rw [measure_compl measurableSet_Icc (by simp [hs]), measure_univ, hs, tsub_self]
  have hne : ∀ᵐ x ∂μ, x ≠ a := by
    apply ae_iff.mpr
    simpa using hsing
  have hcdf (t : ℝ) : ENNReal.ofReal (cdf μ t) = μ (Ioc a t) := by
    rw [ofReal_cdf]
    apply measure_congr
    filter_upwards [hae, hne] with x hx hxa
    change (x ≤ t) = (a < x ∧ x ≤ t)
    simp [lt_of_le_of_ne hx.1 (Ne.symm hxa)]
  have hpos (x : ℝ) (hx : a < x) : 0 < cdf μ x := by
    let t := min x b
    have hat : a < t := lt_min hx hab
    have htb : t ≤ b := min_le_right _ _
    have htx : t ≤ x := min_le_left _ _
    suffices h : 0 < cdf μ t from h.trans_le (monotone_cdf μ htx)
    rw [← ENNReal.ofReal_pos, hcdf]
    by_contra! hn
    have hz : ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))) (Ioc a t) = 0 := by
      rw [← hd]
      exact le_zero_iff.mp hn
    rw [withDensity_apply_eq_zero hf.ennreal_ofReal] at hz
    have hsub : Ioc a t ⊆ {x | ENNReal.ofReal (f x) ≠ 0} ∩ Ioc a t := by
      intro y hy
      exact ⟨(ENNReal.ofReal_pos.mpr (hp y ⟨hy.1.le, hy.2.trans htb⟩)).ne', hy⟩
    have hvol := (measure_mono hsub : volume (Ioc a t) ≤ _)
    rw [hz, Real.volume_Ioc] at hvol
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hat)).not_ge hvol
  refine ⟨hab, hpos, ?_⟩
  intro ε hε
  by_contra! hn
  let t := min b (a + ε / 2)
  have hat : a < t := lt_min hab (by linarith)
  have htb : t ≤ b := min_le_left _ _
  have hsmall : t - a < ε := by
    have := min_le_right b (a + ε / 2)
    dsimp [t]
    linarith
  have hbound : ∀ y ∈ Ioc a t, f y ≤ cdf μ t / ε := by
    intro y hy
    have hq := hn y ⟨hy.1, hy.2.trans htb⟩
    have hprod := (le_div_iff₀ (hp y ⟨hy.1.le, hy.2.trans htb⟩)).mp hq
    apply (le_div_iff₀ hε).mpr
    rw [mul_comm]
    exact hprod.trans (monotone_cdf μ hy.2)
  have hle : ENNReal.ofReal (cdf μ t) ≤ ENNReal.ofReal (cdf μ t / ε) * ENNReal.ofReal (t-a) := by
    have heq : μ (Ioc a t) = ∫⁻ x in Ioc a t, ENNReal.ofReal (f x) := by
      rw [hd, withDensity_apply _ measurableSet_Ioc]
    rw [hcdf, heq]
    calc
      (∫⁻ x in Ioc a t, ENNReal.ofReal (f x)) ≤
          ∫⁻ _ in Ioc a t, ENNReal.ofReal (cdf μ t / ε) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            exact ENNReal.ofReal_le_ofReal (hbound y hy)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [← ENNReal.ofReal_mul (div_nonneg (cdf_nonneg μ t) hε.le)] at hle
  have hle' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg (cdf_nonneg μ t) hε.le) (sub_nonneg.mpr hat.le))).mp hle
  have hlt := mul_lt_mul_of_pos_left hsmall (div_pos (hpos t hat) hε)
  rw [div_mul_cancel₀ _ hε.ne'] at hlt
  exact hlt.not_ge hle'

lemma measurable_sorted {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (v : Fin n → Ω → ℝ) (hv : ∀ j, Measurable (v j)) (i : Fin n) :
    Measurable (fun ω => v (Tuple.sort (fun j => v j ω) i) ω) := by
  classical
  apply measurable_of_Iic
  intro t
  let A (σ : Equiv.Perm (Fin n)) : Set Ω := {ω | Monotone fun j => v (σ j) ω}
  have hA (σ : Equiv.Perm (Fin n)) : MeasurableSet (A σ) := by
    have he : A σ = ⋂ j, ⋂ l, ⋂ (_ : j ≤ l), {ω | v (σ j) ω ≤ v (σ l) ω} := by
      ext ω
      simp [A, Monotone]
    rw [he]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun l =>
      MeasurableSet.iInter fun _ => measurableSet_le (hv _) (hv _)
  have he : (fun ω => v (Tuple.sort (fun j => v j ω) i) ω) ⁻¹' Iic t =
      ⋃ σ : Equiv.Perm (Fin n), A σ ∩ (v (σ i) ⁻¹' Iic t) := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨_, Tuple.monotone_sort (fun j => v j ω), h⟩
    · rintro ⟨σ, hσ, h⟩
      change Monotone ((fun j => v j ω) ∘ ⇑σ) at hσ
      have heq := Tuple.unique_monotone hσ (Tuple.monotone_sort (fun j => v j ω))
      have hi := congrFun heq i
      change v (σ i) ω = v (Tuple.sort (fun j => v j ω) i) ω at hi
      rwa [hi] at h
  rw [he]
  exact MeasurableSet.iUnion fun σ => (hA σ).inter (hv _ measurableSet_Iic)

lemma sorted_third_le {n : ℕ} (v : Fin (n+3) → ℝ) (t : ℝ)
    (i j l : Fin (n+3)) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : v i ≤ t) (hj : v j ≤ t) (hl : v l ≤ t) :
    v (Tuple.sort v ⟨2, by omega⟩) ≤ t := by
  let σ := Tuple.sort v
  by_contra! hh
  have hsmall (p : Fin (n+3)) (hp : v p ≤ t) : (σ.symm p).val < 2 := by
    by_contra! hn
    have hle : (⟨2, by omega⟩ : Fin (n+3)) ≤ σ.symm p := hn
    have h := Tuple.monotone_sort v hle
    change v (σ ⟨2, by omega⟩) ≤ v (σ (σ.symm p)) at h
    rw [Equiv.apply_symm_apply] at h
    exact (hh.trans_le (h.trans hp)).false
  have h₁ := hsmall i hi
  have h₂ := hsmall j hj
  have h₃ := hsmall l hl
  have hd (p q : Fin (n+3)) (h : p ≠ q) : (σ.symm p).val ≠ (σ.symm q).val :=
    fun he => h (σ.symm.injective (Fin.ext he))
  have := hd i j hij
  have := hd i l hil
  have := hd j l hjl
  omega

lemma third_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure ℝ) (n : ℕ) (v : Fin (n+3) → Ω → ℝ)
    (hv : ∀ i, Measurable (v i)) (hi : iIndepFun v P) (hl : ∀ i, HasLaw (v i) μ P)
    (t : ℝ) : P {ω | t < v (Tuple.sort (fun j => v j ω) ⟨2, by omega⟩) ω} ≤
      3 * μ (Ioi t) ^ (n / 3 + 1) := by
  classical
  let e (j : Fin 3) : Fin (n/3+1) ↪ Fin (n+3) :=
    ⟨fun i => ⟨3 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩,
      fun i l h => Fin.ext (by have he := congrArg Fin.val h; dsimp at he; omega)⟩
  let s (j : Fin 3) := Finset.univ.map (e j)
  let A (j : Fin 3) : Set Ω := ⋂ i ∈ s j, (v i) ⁻¹' Ioi t
  have hA (j : Fin 3) : P (A j) = μ (Ioi t) ^ (n/3+1) := by
    dsimp [A]
    rw [hi.measure_inter_preimage_eq_mul (s j) (fun i _ => measurableSet_Ioi)]
    have heq (i : Fin (n+3)) : P (v i ⁻¹' Ioi t) = μ (Ioi t) := by
      rw [← (hl i).map_eq, Measure.map_apply (hv i) measurableSet_Ioi]
    simp [heq, s]
  have hsub : {ω | t < v (Tuple.sort (fun j => v j ω) ⟨2, by omega⟩) ω} ⊆ ⋃ j, A j := by
    intro ω hω
    by_contra h
    have heach (j : Fin 3) : ∃ i : Fin (n/3+1), v (e j i) ω ≤ t := by
      have hj : ω ∉ A j := fun hm => h (mem_iUnion.mpr ⟨j, hm⟩)
      simpa [A, s, not_lt] using hj
    obtain ⟨i, h₀⟩ := heach 0
    obtain ⟨j, h₁⟩ := heach 1
    obtain ⟨l, h₂⟩ := heach 2
    have hd (p q : Fin 3) (i j : Fin (n/3+1)) (hpq : p ≠ q) : e p i ≠ e q j := by
      intro he
      have he' : 3 * i.val + p.val = 3 * j.val + q.val := congrArg Fin.val he
      apply hpq
      apply Fin.ext
      have := p.isLt
      have := q.isLt
      omega
    exact (not_lt_of_ge (sorted_third_le (fun j => v j ω) t _ _ _
      (hd 0 1 i j (by decide)) (hd 0 2 i l (by decide)) (hd 1 2 j l (by decide)) h₀ h₁ h₂)) hω
  calc
    _ ≤ P (⋃ j, A j) := measure_mono hsub
    _ ≤ ∑' j, P (A j) := measure_iUnion_le A
    _ = _ := by simp [hA, tsum_fintype]

lemma third_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ)
    (hpos : ∀ x > a, 0 < cdf μ x)
    (c : (n : ℕ) → Fin (n+3) → Ω → ℝ)
    (hc : ∀ n i, Measurable (c n i)) (hi : ∀ n, iIndepFun (c n) P)
    (hl : ∀ n i, HasLaw (c n i) μ P)
    (hlo : ∀ n, ∀ᵐ ω ∂P, a ≤ c n (Tuple.sort (fun j => c n j ω) ⟨2, by omega⟩) ω) :
    TendstoInMeasure P (fun n ω => c n (Tuple.sort (fun j => c n j ω) ⟨2, by omega⟩) ω)
      atTop (fun _ => a) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  let t := a + ε / 2
  have ht : a < t := by dsimp [t]; linarith
  have hq : μ (Ioi t) < 1 := by
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, ← ofReal_cdf]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top (by simp) (ENNReal.ofReal_pos.mpr (hpos t ht)).ne'
  have hn : Tendsto (fun n : ℕ => n / 3 + 1) atTop atTop := by
    exact tendsto_atTop_atTop.mpr fun m => ⟨3*m, fun n h => by omega⟩
  have hpow := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).comp hn
  have hlim : Tendsto (fun n : ℕ => (3 : ℝ≥0∞) * μ (Ioi t) ^ (n / 3 + 1)) atTop (nhds 0) := by
    simpa [Function.comp_def] using ENNReal.Tendsto.const_mul (a := (3 : ℝ≥0∞)) hpow (Or.inr (by simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro n
  refine le_trans (measure_mono_ae ?_) (third_tail P μ n (c n) (hc n) (hi n) (hl n) t)
  filter_upwards [hlo n] with ω hw
  intro h
  change ε ≤ dist _ a at h
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw)] at h
  change t < _
  dsimp [t]
  linarith

lemma bounded_formula {θ s u v : ℝ} (hθ : θ ∈ Ioo 0 1)
    (hs : s ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    ‖(1 + θ) * s^2 / 2 + (max (u - θ*s) 0)^2 / (2*(1-θ)) - v^2‖ ≤
      1 + 1 / (2*(1-θ)) := by
  have hθ₀ := hθ.1
  have hθ₁ := hθ.2
  have hd : 0 < 2 * (1-θ) := by linarith
  have hmul := mul_nonneg hθ₀.le hs.1
  have hm₀ : 0 ≤ max (u - θ*s) 0 := le_max_right _ _
  have hm₁ : max (u - θ*s) 0 ≤ 1 := max_le (by linarith [hu.2]) zero_le_one
  have hvsq : v^2 ≤ 1 := by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2), hv.2]
  have hssq : s^2 ≤ 1 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.2]
  have hmsq : (max (u - θ*s) 0)^2 ≤ 1 := by
    nlinarith [mul_nonneg hm₀ (sub_nonneg.mpr hm₁)]
  have hfirst : (1+θ)*s^2/2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hssq (by linarith : 0 ≤ 1+θ)
    linarith
  have hsecond := div_le_div_of_nonneg_right hmsq hd.le
  have hnon : 0 ≤ (1 + θ) * s^2 / 2 + (max (u - θ*s) 0)^2 / (2*(1-θ)) := by
    positivity
  have hnon' : 0 ≤ 1 / (2*(1-θ)) := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [sq_nonneg v]

lemma formula_diag {θ z : ℝ} (hθ : θ ∈ Ioo 0 1) (hz : 0 ≤ z) :
    (1 + θ) * z^2 / 2 + (max (z - θ*z) 0)^2 / (2*(1-θ)) - z^2 = 0 := by
  have h : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hm : 0 ≤ z - θ*z := by nlinarith [mul_nonneg h.le hz]
  rw [max_eq_left hm]
  field_simp [h.ne']
  ring

lemma finish {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a b r θ : ℝ) (ha : 0 < a) (hab : a < b) (hθ : θ ∈ Ioo 0 1)
    (q : ℝ → ℝ) (hq : Measurable q) (hqpos : ∀ x ∈ Icc a b, 0 ≤ q x)
    (hqmono : MonotoneOn q (Icc a b))
    (hqsmall : ∀ ε > 0, ∃ t ∈ Ioc a b, q t < ε) (hr : b + q b < r)
    (U V W : ℕ → Ω → ℝ) (hU : ∀ n, Measurable (U n)) (hV : ∀ n, Measurable (V n))
    (hW : ∀ n, Measurable (W n))
    (hmem : ∀ᵐ ω ∂P, ∀ n, U n ω ∈ Icc a b ∧ V n ω ∈ Icc a b ∧ W n ω ∈ Icc a b)
    (hord : ∀ n ω, U n ω ≤ W n ω ∧ V n ω ≤ W n ω)
    (hlim : TendstoInMeasure P W atTop (fun _ => a)) :
    let T := fun x : ℝ => 1 - x/r
    let S := fun x => T x - q x/r
    Tendsto (fun n => ∫ ω, (1+θ)*(S (U n ω))^2/2 +
        (max (S (V n ω) - θ*S (U n ω)) 0)^2/(2*(1-θ)) - (T (W n ω))^2 ∂P)
      atTop (nhds 0) := by
  intro T S
  let D (n : ℕ) (ω : Ω) := (1+θ)*(S (U n ω))^2/2 +
      (max (S (V n ω) - θ*S (U n ω)) 0)^2/(2*(1-θ)) - (T (W n ω))^2
  change Tendsto (fun n => ∫ ω, D n ω ∂P) atTop (nhds 0)
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hrb : b < r := by linarith [hqpos b hb]
  have hr₀ : 0 < r := by linarith
  have htmem (x : ℝ) (hx : x ∈ Icc a b) : T x ∈ Icc 0 1 := by
    have hx₀ : 0 ≤ x := ha.le.trans hx.1
    have hxr : x ≤ r := hx.2.trans hrb.le
    have h₀ := div_nonneg hx₀ hr₀.le
    have h₁ : x/r ≤ 1 := (div_le_iff₀ hr₀).2 (by simpa using hxr)
    change 0 ≤ 1 - x/r ∧ 1 - x/r ≤ 1
    constructor <;> linarith
  have hsmem (x : ℝ) (hx : x ∈ Icc a b) : S x ∈ Icc 0 1 := by
    have hxq := hqmono hx hb hx.2
    have hx' := hx.2
    have h₀ := div_nonneg (hqpos x hx) hr₀.le
    have h₁ : (x+q x)/r ≤ 1 := (div_le_iff₀ hr₀).2 (by linarith)
    rw [add_div] at h₁
    change 0 ≤ 1 - x/r - q x/r ∧ 1 - x/r - q x/r ≤ 1
    have ht := (htmem x hx).2
    change 1 - x/r ≤ 1 at ht
    constructor <;> linarith
  have hmeas (n : ℕ) : Measurable (D n) := by
    have hT : Measurable T := by dsimp [T]; fun_prop
    have hS : Measurable S := hT.sub (hq.div measurable_const)
    have h₁ := hS.comp (hU n)
    have h₂ := hS.comp (hV n)
    have h₃ := hT.comp (hW n)
    dsimp [D]
    fun_prop
  have hq_lim (z : ℕ → ℝ) (hz : ∀ n, z n ∈ Icc a b) (hl : Tendsto z atTop (nhds a)) :
      Tendsto (fun n => q (z n)) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨t, ht, htε⟩ := hqsmall ε hε
    filter_upwards [hl.eventually (gt_mem_nhds ht.1)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hqpos _ (hz n))]
    exact (hqmono (hz n) ⟨ht.1.le, ht.2⟩ hn.le).trans_lt htε
  have hT_lim (z : ℕ → ℝ) (hl : Tendsto z atTop (nhds a)) :
      Tendsto (fun n => T (z n)) atTop (nhds (T a)) :=
    tendsto_const_nhds.sub (hl.div_const _)
  have hS_lim (z : ℕ → ℝ) (hz : ∀ n, z n ∈ Icc a b) (hl : Tendsto z atTop (nhds a)) :
      Tendsto (fun n => S (z n)) atTop (nhds (T a)) := by
    simpa only [zero_div, sub_zero] using (hT_lim z hl).sub ((hq_lim z hz hl).div_const r)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (hlim.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let B := 1 + 1 / (2*(1-θ))
  have hh : Tendsto (fun n => ∫ ω, D (ns (ms n)) ω ∂P) atTop
      (nhds (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · exact fun n => (hmeas _).aestronglyMeasurable
    · exact integrable_const B
    · intro n
      filter_upwards [hmem] with ω hw
      obtain ⟨hu,hv,hw⟩ := hw (ns (ms n))
      exact bounded_formula hθ (hsmem _ hu) (hsmem _ hv) (htmem _ hw)
    · filter_upwards [hmem, hms] with ω hm hw
      let k := fun n => ns (ms n)
      have hu : Tendsto (fun n => U (k n) ω) atTop (nhds a) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
          (fun n => (hm (k n)).1.1) (fun n => (hord (k n) ω).1)
      have hv : Tendsto (fun n => V (k n) ω) atTop (nhds a) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
          (fun n => (hm (k n)).2.1.1) (fun n => (hord (k n) ω).2)
      have hu' := hS_lim _ (fun n => (hm (k n)).1) hu
      have hv' := hS_lim _ (fun n => (hm (k n)).2.1) hv
      have hw' := hT_lim _ hw
      have hc₁ : Tendsto (fun _ : ℕ => 1+θ) atTop (nhds (1+θ)) := tendsto_const_nhds
      have hc₂ : Tendsto (fun _ : ℕ => θ) atTop (nhds θ) := tendsto_const_nhds
      have hc₀ : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
      have h₁ := (hc₁.mul (hu'.pow 2)).div_const 2
      have h₂ := (((hv'.sub (hc₂.mul hu')).max hc₀).pow 2).div_const (2*(1-θ))
      have hh := (h₁.add h₂).sub (hw'.pow 2)
      have hd := formula_diag hθ (htmem a ⟨le_rfl, hab.le⟩).1
      change Tendsto (fun n => D (k n) ω) atTop (nhds 0)
      rw [← hd]
      exact hh
  simpa using hh

end OMA.S_mo_184217

open OMA.S_mo_184217

theorem OMA.solution : type_of% @OMA.S_mo_184217.main := by
  intro Ω mΩ P hP μ hμ a b θ r f ha hsupport hf hf_nonneg hf_pos hdensity hmono hθ hr c hc hindep hlaw C S X Y
  left
  obtain ⟨hab, hpos, hsmall⟩ := lower_endpoint μ hsupport hf hf_pos hdensity
  have hrows : ∀ᵐ ω ∂P, ∀ n i, c n i ω ∈ Icc a b := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro i
    have hm : MeasurableSet (c n i ⁻¹' Icc a b) := (hc n i) measurableSet_Icc
    have he : P (c n i ⁻¹' Icc a b) = 1 := by
      rw [← Measure.map_apply (hc n i) measurableSet_Icc, (hlaw n i).map_eq, hsupport]
    apply ae_iff.mpr
    change P (c n i ⁻¹' Icc a b)ᶜ = 0
    rw [measure_compl hm (measure_ne_top _ _), measure_univ, he, tsub_self]
  let U (n : ℕ) := C n ⟨0, by omega⟩
  let V (n : ℕ) := C n ⟨1, by omega⟩
  let W (n : ℕ) := C n ⟨2, by omega⟩
  have hmem : ∀ᵐ ω ∂P, ∀ n, U n ω ∈ Icc a b ∧ V n ω ∈ Icc a b ∧ W n ω ∈ Icc a b := by
    filter_upwards [hrows] with ω hw
    exact fun n => ⟨hw n _, hw n _, hw n _⟩
  have hlo (n : ℕ) : ∀ᵐ ω ∂P, a ≤ W n ω := by
    filter_upwards [hmem] with ω hw
    exact (hw n).2.2.1
  have hlim : TendstoInMeasure P W atTop (fun _ => a) :=
    third_limit P μ a hpos c hc hindep hlaw hlo
  have hmC (n : ℕ) (i : Fin (n+3)) : Measurable (C n i) := measurable_sorted (c n) (hc n) i
  have hord (n : ℕ) (ω : Ω) : U n ω ≤ W n ω ∧ V n ω ≤ W n ω := by
    have hm := Tuple.monotone_sort (fun i => c n i ω)
    exact ⟨hm (show (⟨0, by omega⟩ : Fin (n+3)) ≤ ⟨2, by omega⟩ from by change 0 ≤ (2 : ℕ); omega),
      hm (show (⟨1, by omega⟩ : Fin (n+3)) ≤ ⟨2, by omega⟩ from by change 1 ≤ (2 : ℕ); omega)⟩
  let q (x : ℝ) := cdf μ x / f x
  have hq : Measurable q := (monotone_cdf μ).measurable.div hf
  have hqpos (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ q x :=
    div_nonneg (cdf_nonneg μ x) (hf_pos x hx).le
  have hh := finish P a b r θ ha hab hθ q hq hqpos hmono hsmall hr U V W
    (fun n => hmC n _) (fun n => hmC n _) (fun n => hmC n _) hmem hord hlim
  have he : S = fun x => 1 - x/r - q x/r := by
    funext x
    dsimp [S, q]
    rw [div_div, mul_comm (f x) r]
  simpa only [Y, X, he, U, V, W] using hh
