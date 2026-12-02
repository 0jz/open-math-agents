import OMAStatements.S_mo_154666

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology
namespace OMA.BE
open Real

noncomputable def K (z : ℝ) := ∫ t in (0:ℝ)..1, (1-t)*cos (t*z)
noncomputable def Q (z t : ℝ) := (1-t)*z*sinc (t*z)
noncomputable def H (z : ℝ) := ∫ t in Ioc (0:ℝ) 1, Q z t

lemma Kzero : K 0 = 1/2 := by
  simp only [K, mul_zero, cos_zero, mul_one]
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => x-x^2/2) (1-t) t := by
    convert (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1 <;> (try rfl) <;> simp [id_def] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) ((by fun_prop : Continuous (fun t : ℝ => 1-t)).intervalIntegrable _ _)]
  norm_num

lemma Kformula {z : ℝ} (hz : z ≠ 0) : K z = (1-cos z)/z^2 := by
  let f := fun t : ℝ => (1-t)*sin (t*z)/z - cos (t*z)/z^2
  have hd (t : ℝ) : HasDerivAt f ((1-t)*cos (t*z)) t := by
    convert ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul
      ((hasDerivAt_id t).mul_const z).sin).div_const z).sub
      (((hasDerivAt_id t).mul_const z).cos.div_const (z^2)) using 1 <;> (try rfl) <;> (try dsimp [f]) <;> (try field_simp) <;> ring
  unfold K
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous (fun t : ℝ => (1-t)*cos (t*z))).intervalIntegrable _ _)]
  simp [f]
  ring

lemma Knon (z : ℝ) : 0 ≤ K z := by
  by_cases hz : z = 0
  · rw [hz, Kzero]; norm_num
  rw [Kformula hz]
  exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

lemma Kbound (z : ℝ) : K z ≤ 1 := by
  unfold K
  calc
    _ ≤ ∫ t : ℝ in 0..1, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on zero_le_one ((by fun_prop : Continuous (fun t : ℝ => (1-t)*cos (t*z))).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      intro t ht
      exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (cos_le_one _)).trans (by linarith [ht.1])
    _ = 1 := by simp

lemma Qformula (z t : ℝ) (ht : t ≠ 0) : Q z t = (1-t)*(sin (t*z)/t) := by
  by_cases hz : z = 0
  · simp [Q, hz]
  rw [Q, sinc_of_ne_zero (mul_ne_zero ht hz)]
  field_simp

lemma hdH (z : ℝ) : HasDerivAt H (K z) z := by
  let V := volume.restrict (Ioc (0:ℝ) 1)
  have hQ (z t : ℝ) : HasDerivAt (Q · t) ((1-t)*cos (t*z)) z := by
    by_cases ht : t = 0
    · subst t
      have he : (fun u => Q u 0) = id := by funext u; simp [Q]
      rw [he]; simpa using hasDerivAt_id z
    simp_rw [Qformula _ _ ht]
    convert (((hasDerivAt_id z).const_mul t).sin.div_const t).const_mul (1-t) using 1 <;> (try rfl) <;> (try field_simp) <;> rfl
  have hmeas (z : ℝ) : Continuous (Q z) := by unfold Q; fun_prop
  have hi (z : ℝ) : Integrable (Q z) V := (hmeas z).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V) (F := Q)
      (bound := fun _ => (1:ℝ)) (x₀ := z) (s := univ) univ_mem
      (Filter.Eventually.of_forall fun x => (hmeas x).aestronglyMeasurable) (hi z)
      (F' := fun z t => (1-t)*cos (t*z)) (by fun_prop)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (abs_cos_le_one _)).trans (by linarith [ht.1]))
      (integrable_const _) (Filter.Eventually.of_forall fun t x _ => hQ x t)
  unfold K H
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact hv.2

lemma Kcontinuous : Continuous K := by
  unfold K
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply continuous_of_dominated (bound := fun _ => (1:ℝ))
  · intro x; fun_prop
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (abs_cos_le_one _)).trans (by linarith [ht.1])
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun _ => by fun_prop

lemma Kint : Integrable K := by
  apply (integrable_inv_one_add_sq.const_mul 4).mono' Kcontinuous.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Knon x)]
  by_cases hx : x^2 ≤ 1
  · refine (Kbound x).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  rw [Kformula hx0, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hcos := mul_le_mul_of_nonneg_right (neg_one_le_cos x) (show 0 ≤ 1+x^2 by positivity)
  nlinarith

noncomputable def M : ℝ := ∫ z, K z

lemma Mpos : 0 < M := by
  unfold M
  apply (integral_pos_iff_support_of_nonneg Knon Kint).2
  exact Kcontinuous.isOpen_support.measure_pos volume ⟨0, by norm_num [Function.mem_support, Kzero]⟩

lemma coreMass : ∃ R : ℝ, 0 < R ∧ 3*M/4 ≤ ∫ z in Icc (-R) R, K z := by
  have ht : Tendsto (fun r : ℝ => ∫ z in Metric.closedBall (0:ℝ) r, K z) atTop (𝓝 M) := (aecover_closedBall (μ := volume) (x := (0:ℝ)) (r := id) tendsto_id).integral_tendsto_of_countably_generated Kint
  have hh : ∀ᶠ r : ℝ in atTop, 3*M/4 < ∫ z in Metric.closedBall (0:ℝ) r, K z := ht.eventually (Ioi_mem_nhds (by linarith [Mpos]))
  obtain ⟨r, hr, h⟩ := ((eventually_gt_atTop (0:ℝ)).and hh).exists
  refine ⟨r, hr, ?_⟩
  simpa [Real.closedBall_eq_Icc] using h.le

lemma IicFTC {g : ℝ → ℝ} (hi : Integrable g) (hc : Continuous g) (a : ℝ) :
    HasDerivAt (fun x => ∫ t in Iic x, g t) (g a) a := by
  have h (x y : ℝ) (hxy : x ≤ y) :
      (∫ t in Iic x, g t) + ∫ t in Ioc x y, g t = ∫ t in Iic y, g t := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
      Iic_union_Ioc_eq_Iic hxy]
  have he (x : ℝ) : (∫ t in Iic x, g t) = (∫ t in Iic a, g t) + ∫ t in a..x, g t := by
    rcases le_total a x with hax | hxa
    · rw [intervalIntegral.integral_of_le hax, h a x hax]
    · rw [intervalIntegral.integral_of_ge hxa]; linarith [h x a hxa]
  rw [show (fun x => ∫ t in Iic x, g t) = (fun x => (∫ t in Iic a, g t) + ∫ t in a..x, g t) from funext he]
  exact ((intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt.const_add _)

lemma Hformula (x : ℝ) : (∫ t in Iic x, K t) = (∫ t in Iic (0:ℝ), K t) + H x := by
  have hd (x : ℝ) : HasDerivAt (fun x => (∫ t in Iic x, K t) - H x) 0 x := by
    have h := (IicFTC Kint Kcontinuous x).sub (hdH x)
    rw [sub_self] at h
    exact h
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  have hzero : H 0 = 0 := by simp [H, Q]
  rw [hzero, sub_zero] at he
  linarith

lemma smoothing (R : ℝ) (hR : 0 < R) (hcore : 3*M/4 ≤ ∫ z in Icc (-R) R, K z)
    (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G) (L : ℝ) (hL : 0 ≤ L)
    (hFG : ∀ x, |F x-G x| ≤ 1) (hcont : ∀ x y, x ≤ y → G y-G x ≤ L*(y-x))
    (T A : ℝ) (hT : 0 < T)
    (hsm : ∀ x, |∫ z, K z*(F (x-z/T)-G (x-z/T))| ≤ A) (x : ℝ) :
    |F x-G x| ≤ 2*A/M+4*L*R/T := by
  let d := fun x => F x-G x
  let D := sSup (range d ∪ range (fun x => -d x))
  let S := Icc (-R) R
  let m := ∫ z in S, K z
  let e := 2*L*R/T
  have hm : 0 < m := by change 3*M/4 ≤ m at hcore; linarith [Mpos]
  have hB : BddAbove (range d ∪ range (fun x => -d x)) := by
    refine ⟨1, ?_⟩
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact (le_abs_self _).trans (hFG x)
    · exact (neg_le_abs _).trans (hFG x)
  have hd (x : ℝ) : d x ≤ D := le_csSup hB (Or.inl (mem_range_self x))
  have hnd (x : ℝ) : -d x ≤ D := le_csSup hB (Or.inr (mem_range_self x))
  have hD : 0 ≤ D := by linarith [hd 0, hnd 0]
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hi (x : ℝ) : Integrable (fun z => K z*d (x-z/T)) := by
    have hme : Measurable (fun z => K z*d (x-z/T)) := Kcontinuous.measurable.mul
      ((hF.measurable.sub hG.measurable).comp (by fun_prop))
    refine Kint.mono' hme.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Knon z)]
    exact mul_le_of_le_one_right (Knon z) (hFG _)
  have hcompare (U : ℝ → ℝ) (hU : Integrable (fun z => K z*U z)) (v : ℝ)
      (hlo : ∀ z, -D ≤ U z) (hhi : ∀ z ∈ S, v-e ≤ U z)
      (hIU : (∫ z, K z*U z) ≤ A) : m*v ≤ A+m*e+(M-m)*D := by
    have ha := setIntegral_mono_on (Kint.mul_const (v-e)).integrableOn hU.integrableOn
      (measurableSet_Icc : MeasurableSet S) (fun z hz => mul_le_mul_of_nonneg_left (hhi z hz) (Knon z))
    have hb := setIntegral_mono_on (Kint.mul_const (-D)).integrableOn hU.integrableOn
      (measurableSet_Icc : MeasurableSet S).compl (fun z _ => mul_le_mul_of_nonneg_left (hlo z) (Knon z))
    rw [integral_mul_const] at ha hb
    have hc := integral_add_compl (measurableSet_Icc : MeasurableSet S) hU
    have hk := integral_add_compl (measurableSet_Icc : MeasurableSet S) Kint
    have hk' : (∫ z in Sᶜ, K z) = M-m := by dsimp [M,m]; linarith
    rw [hk'] at hb
    change m*(v-e) ≤ _ at ha
    linarith
  have ends (z : ℝ) (hz : z ∈ S) : -(R/T) ≤ z/T ∧ z/T ≤ R/T := by
    exact ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right hz.1 hT.le, div_le_div_of_nonneg_right hz.2 hT.le⟩
  have ee : 2*R/T = R/T+R/T := by ring
  have he' : L*(2*R/T) = 2*L*R/T := by ring
  have hfull (x : ℝ) : m*d x ≤ A+m*e+(M-m)*D := by
    let y := x+R/T
    refine hcompare (fun z => d (y-z/T)) (hi y) _ (fun z => neg_le.mp (hnd _)) ?_ ((le_abs_self _).trans (hsm y))
    intro z hz
    have ha : x ≤ y-z/T := by dsimp [y]; linarith [(ends z hz).2]
    have hb : y-z/T-x ≤ 2*R/T := by dsimp [y]; rw [ee]; linarith [(ends z hz).1]
    have hc := mul_le_mul_of_nonneg_left hb hL
    have hg := hcont x (y-z/T) ha
    have hf := hF ha
    dsimp [d,e]
    linarith
  have hfuln (x : ℝ) : m*(-d x) ≤ A+m*e+(M-m)*D := by
    let y := x-R/T
    have hU : Integrable (fun z => K z * -d (y-z/T)) := by
      simp only [mul_neg]
      change Integrable (-(fun z => K z*d (y-z/T))) _
      exact (hi y).neg
    refine hcompare (fun z => -d (y-z/T)) hU _ (fun z => neg_le_neg (hd _)) ?_ ?_
    · intro z hz
      have ha : y-z/T ≤ x := by dsimp [y]; linarith [(ends z hz).1]
      have hb : x-(y-z/T) ≤ 2*R/T := by dsimp [y]; rw [ee]; linarith [(ends z hz).2]
      have hc := mul_le_mul_of_nonneg_left hb hL
      have hg := hcont (y-z/T) x ha
      have hf := hF ha
      dsimp [d,e]
      linarith
    · simp only [mul_neg, integral_neg]
      exact (neg_le_abs _).trans (hsm y)
  have hsup : D ≤ (A+m*e+(M-m)*D)/m := by
    apply csSup_le ⟨d 0, Or.inl (mem_range_self 0)⟩
    rintro _ (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hfull x)
    · exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hfuln x)
  have hmM : m ≤ M := setIntegral_le_integral Kint (ae_of_all _ Knon)
  have key := (le_div_iff₀ hm).mp hsup
  have hh : M/2*D ≤ A+M*e := by
    change 3*M/4 ≤ m at hcore
    nlinarith [mul_le_mul_of_nonneg_right hcore hD, mul_le_mul_of_nonneg_right hmM he]
  have hd' : D ≤ 2*A/M+2*e := by
    rw [show 2*A/M+2*e = (2*A+2*e*M)/M by field_simp [Mpos.ne']]
    exact (le_div_iff₀ Mpos).2 (by nlinarith)
  have ha : |d x| ≤ D := abs_le.mpr ⟨neg_le.mp (hnd _), hd _⟩
  exact ha.trans (hd'.trans_eq (by dsimp [e]; ring))

noncomputable def L : ℝ := (Real.sqrt (2*Real.pi))⁻¹

lemma gaussianLip (x y : ℝ) (hxy : x ≤ y) :
    cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x ≤ L*(y-x) := by
  let g := gaussianPDFReal 0 1
  have hg := integrable_gaussianPDFReal 0 1
  have hn := gaussianPDFReal_nonneg 0 1
  have he (z : ℝ) : cdf (gaussianReal 0 1) z = ∫ t in Iic z, g t := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg hn)]
  rw [he, he]
  have hu := setIntegral_union (μ := volume) (Iic_disjoint_Ioc (a := x) (b := x) (c := y) le_rfl) measurableSet_Ioc hg.integrableOn hg.integrableOn
  rw [Iic_union_Ioc_eq_Iic hxy] at hu
  rw [hu, add_sub_cancel_left]
  calc
    _ ≤ ∫ t in Ioc x y, L := by
      apply setIntegral_mono_on hg.integrableOn ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      intro t _
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, L]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by have := sq_nonneg t; linarith))
    _ = _ := by simp [max_eq_left (sub_nonneg.mpr hxy), mul_comm]

end OMA.BE

namespace OMA.BE
open Complex

lemma qint {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable (id : ℝ → ℝ) μ) (T x : ℝ) :
    Integrable (fun p : ℝ × ℝ => Q (T*(x-p.1)) p.2) (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  let V := volume.restrict (Ioc (0:ℝ) 1)
  have hg : Integrable (fun y => T*(x-y)) μ := ((integrable_const x).sub hμ).const_mul T
  apply ((hg.norm).mul_prod (integrable_const (μ := V) (1:ℝ))).mono' (by unfold Q; fun_prop)
  have hp : ∀ᵐ p ∂μ.prod V, p ∈ univ ×ˢ Ioc (0:ℝ) 1 := by
    rw [show μ.prod V = (μ.prod volume).restrict (univ ×ˢ Ioc (0:ℝ) 1) by rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)
  filter_upwards [hp] with p hp
  have ht := hp.2
  dsimp [Q]
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), mul_one]
  have h := mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one (p.2*(T*(x-p.1)))) (mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg (T*(x-p.1))))
  nlinarith [mul_nonneg ht.1.le (abs_nonneg (T*(x-p.1)))]

lemma imexp (a : ℝ) : (Complex.exp ((a:ℂ)*I)).im = Real.sin a := by
  rw [Complex.exp_mul_I]
  simp [Real.sin]

lemma qcf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x T t : ℝ) (ht : t ≠ 0) :
    (∫ y, Q (T*(x-y)) t ∂μ) =
      -((1-t)/t) * (Complex.exp (((-(t*T*x):ℝ):ℂ) * I) * charFun μ (t*T)).im := by
  have he (z : ℝ) : Q z t = -((1-t)/t)*Real.sin (-(t*z)) := by
    rw [Qformula _ _ ht, Real.sin_neg]
    ring
  simp_rw [he, integral_const_mul]
  congr 1
  have hi : Integrable (fun y : ℝ => Complex.exp (((-(t*(T*(x-y))):ℝ):ℂ)*I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hprod : (∫ y : ℝ, Complex.exp (((-(t*(T*(x-y))):ℝ):ℂ)*I) ∂μ) =
      Complex.exp (((-(t*T*x):ℝ):ℂ) * I) * charFun μ (t*T) := by
    rw [charFun_apply_real, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hprod, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]
  exact integral_congr_ae (ae_of_all _ fun y => (imexp _).symm)

lemma smoothFormula (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (id : ℝ → ℝ) μ) (T x : ℝ) (hT : 0 < T) :
    (∫ z, K z * cdf μ (x-z/T)) = (∫ t in Iic (0:ℝ), K t) +
      ∫ t in Ioc (0:ℝ) 1, ∫ y, Q (T*(x-y)) t ∂μ := by
  let A : Set (ℝ × ℝ) := {p | p.2 ≤ x-p.1/T}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) (by fun_prop)
  let f (z y : ℝ) := A.indicator (fun p => K p.1) (z,y)
  have hDom : Integrable (fun p : ℝ × ℝ => K p.1) (volume.prod μ) := Kint.comp_fst μ
  have hI : Integrable (Function.uncurry f) (volume.prod μ) := hDom.indicator hA
  have hfst (z : ℝ) : (∫ y, f z y ∂μ) = K z * cdf μ (x-z/T) := by
    have he : f z = (Iic (x-z/T)).indicator (fun _ => K z) := by funext y; rfl
    rw [he, integral_indicator measurableSet_Iic, setIntegral_const, cdf_eq_real]
    simp [mul_comm]
  have hsnd (y : ℝ) : (∫ z, f z y) = ∫ z in Iic (T*(x-y)), K z := by
    have he : (fun z => f z y) = (Iic (T*(x-y))).indicator K := by
      funext z
      have hz : (z,y) ∈ A ↔ z ∈ Iic (T*(x-y)) := by
        change y ≤ x-z/T ↔ z ≤ T*(x-y)
        rw [mul_comm T, ← div_le_iff₀ hT]
        constructor <;> intro h <;> linarith
      by_cases hy : (z,y) ∈ A <;> simp [f, hy, hz.mp, hz.not.mp]
    rw [he, integral_indicator measurableSet_Iic]
  have hh : Integrable (fun y => H (T*(x-y))) μ := (qint hμ T x).integral_prod_left
  calc
    _ = ∫ z, ∫ y, f z y ∂μ := integral_congr_ae (ae_of_all _ fun z => (hfst z).symm)
    _ = ∫ y, (∫ t in Iic (0:ℝ), K t) + H (T*(x-y)) ∂μ := by
      rw [integral_integral_swap hI]
      exact integral_congr_ae (ae_of_all _ fun y => (hsnd y).trans (Hformula _))
    _ = _ := by
      rw [integral_add (integrable_const _) hh]
      simp only [integral_const, probReal_univ, one_smul]
      congr 1
      exact integral_integral_swap (qint hμ T x)

noncomputable def J : ℝ := ∫ u in Ioi (0:ℝ), u^2*Real.exp (-u^2/6)

lemma smoothBound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν)
    (T b x : ℝ) (hT : 0 < T) (hb : 0 ≤ b)
    (hdec : ∀ u ∈ Icc 0 T, ‖charFun μ u-charFun ν u‖ ≤ b*u^3*Real.exp (-u^2/6)) :
    |∫ z, K z*(cdf μ (x-z/T)-cdf ν (x-z/T))| ≤ b*J := by
  let V := volume.restrict (Ioc (0:ℝ) 1)
  let g := fun u : ℝ => u^2*Real.exp (-u^2/6)
  have hg : IntegrableOn g (Ioi (0:ℝ)) := by
    convert integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/6) (by norm_num : (-1:ℝ) < 2) using 1
    funext u
    rw [Real.rpow_two]
    unfold g
    congr 2 <;> ring
  have hgc : Continuous g := by unfold g; fun_prop
  have hgn (u : ℝ) : 0 ≤ g u := by unfold g; positivity
  have hiC (m : Measure ℝ) : Integrable (fun z => K z*cdf m (x-z/T)) := by
    refine Kint.mono' (Kcontinuous.measurable.mul ((monotone_cdf m).measurable.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Knon z) (cdf_nonneg m _))]
    exact mul_le_of_le_one_right (Knon z) (cdf_le_one m _)
  simp_rw [mul_sub]
  rw [integral_sub (hiC μ) (hiC ν), smoothFormula μ hμ T x hT, smoothFormula ν hν T x hT, add_sub_add_left_eq_sub,
    ← integral_sub (qint hμ T x).integral_prod_right (qint hν T x).integral_prod_right]
  have hpoint (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      |(∫ y, Q (T*(x-y)) t ∂μ)-(∫ y, Q (T*(x-y)) t ∂ν)| ≤ b*T*g (t*T) := by
    have ht0 : 0 < t := ht.1
    rw [qcf μ x T t ht0.ne', qcf ν x T t ht0.ne', ← mul_sub]
    let a := Complex.exp (((-(t*T*x):ℝ):ℂ)*I)
    have he : (a * charFun μ (t*T)).im - (a * charFun ν (t*T)).im = (a*(charFun μ (t*T)-charFun ν (t*T))).im := by rw [mul_sub, Complex.sub_im]
    change |(-((1-t)/t)) * ((a * charFun μ (t*T)).im-(a * charFun ν (t*T)).im)| ≤ _
    rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.2) ht0.le)]
    have ha := Complex.abs_im_le_norm (a*(charFun μ (t*T)-charFun ν (t*T)))
    rw [norm_mul, show ‖a‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul] at ha
    have hh := hdec (t*T) ⟨by positivity, by simpa using mul_le_mul_of_nonneg_right ht.2 hT.le⟩
    calc
      _ ≤ (1/t)*(b*(t*T)^3*Real.exp (-(t*T)^2/6)) :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith) ht0.le) (ha.trans hh) (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [g]; field_simp
  have hi : Integrable (fun t => b*T*g (t*T)) V := by
    exact ((by fun_prop : Continuous (fun t => b*T*g (t*T))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  calc
    _ ≤ ∫ t in Ioc (0:ℝ) 1, b*T*g (t*T) := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs]; exact hpoint t ht)
    _ ≤ _ := by
      rw [integral_const_mul]
      have he := intervalIntegral.integral_comp_mul_right g (a := 0) (b := 1) hT.ne'
      simp only [zero_mul, one_mul] at he
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hT.le] at he
      rw [he, smul_eq_mul, mul_assoc b, ← mul_assoc T, mul_inv_cancel₀ hT.ne', one_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hg (ae_of_all _ fun u => hgn u) (ae_of_all _ fun u hu => hu.1)) hb

lemma taylor (μ : Measure ℝ) [IsProbabilityMeasure μ] (h3 : MemLp (id : ℝ → ℝ) 3 μ)
    (h0 : (∫ x : ℝ, x ∂μ) = 0) (h2 : (∫ x : ℝ, x^2 ∂μ) = 1) (t : ℝ) (ht : 0 ≤ t) :
    ‖charFun μ t - (1 - (t : ℂ)^2/2)‖ ≤ (∫ x : ℝ, |x|^3 ∂μ) * t^3 / 6 := by
  let b := ∫ x : ℝ, |x|^3 ∂μ
  have h3i : Integrable (fun x : ℝ => |x|^3) μ := by simpa [Real.norm_eq_abs] using h3.integrable_norm_pow'
  by_cases he : t = 0
  · simp [he]
  have hc : ContDiff ℝ 3 (charFun μ) := contDiff_charFun h3
  have hs : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc (Ne.symm he)
  have hi (n : ℕ) (hn : n ≤ 3) (x : ℝ) (hx : x ∈ uIcc 0 t) :
      iteratedDerivWithin n (charFun μ) (uIcc 0 t) x = iteratedDeriv n (charFun μ) x :=
    iteratedDerivWithin_eq_iteratedDeriv hs (hc.contDiffAt.of_le (by exact_mod_cast hn)) hx
  have hh (n : ℕ) (hn : n ≤ 3) := iteratedDeriv_charFun_zero (n := n) (h3.mono_exponent (by exact_mod_cast hn))
  have hpoly : taylorWithinEval (charFun μ) 2 (uIcc 0 t) 0 t = (1 - (t : ℂ)^2/2) := by
    rw [taylor_within_apply]
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, sub_zero,
      hi 0 (by norm_num) _ left_mem_uIcc, hi 1 (by norm_num) _ left_mem_uIcc, hi 2 (by norm_num) _ left_mem_uIcc,
      hh 0 (by norm_num), hh 1 (by norm_num), hh 2 (by norm_num)]
    simp [← ofReal_pow, h0, h2, I_sq, RCLike.real_smul_eq_coe_mul]
    ring
  have hr := taylor_integral_remainder (f := charFun μ) (x := t) (x₀ := 0) (n := 2) hc.contDiffOn
  rw [hpoly] at hr
  rw [hr]
  have hbound (x : ℝ) : ‖iteratedDeriv 3 (charFun μ) x‖ ≤ b := by
    rw [iteratedDeriv_charFun (n := 3) h3, norm_mul, norm_pow, norm_I, one_pow, one_mul]
    apply norm_integral_le_of_norm_le h3i
    filter_upwards [] with y
    simp [← ofReal_mul, Complex.norm_exp_ofReal_mul_I, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in 0..t, (t-x)^2/2*b := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht _ ((by fun_prop : Continuous (fun x : ℝ => (t-x)^2/2*b)).intervalIntegrable _ _)
      filter_upwards [] with x hx
      have hxu : x ∈ uIcc 0 t := Icc_subset_uIcc (Ioc_subset_Icc_self hx)
      rw [hi 3 (by decide) x hxu, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      norm_num
      exact mul_le_mul_of_nonneg_left (hbound x) (by positivity)
    _ = b*t^3/6 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
      have heq := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2) t (a := 0) (b := t)
      simp only [sub_self, sub_zero] at heq
      rw [heq, integral_pow]
      ring

lemma powdiff {a b : ℂ} {r : ℝ} (hr : 0 ≤ r) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a^(n+1) - b^(n+1)‖ ≤ (n+1:ℝ) * r^n * ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1+1) - b^(n+1+1) = a * (a^(n+1)-b^(n+1)) + b^(n+1)*(a-b) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow]
    calc
      _ ≤ r * ((n+1:ℝ)*r^n*‖a-b‖) + r^(n+1)*‖a-b‖ := by gcongr
      _ = _ := by push_cast; rw [pow_succ r]; ring

lemma momOne (μ : Measure ℝ) [IsProbabilityMeasure μ] (h3 : MemLp (id : ℝ → ℝ) 3 μ)
    (h2 : (∫ x : ℝ, x^2 ∂μ) = 1) : 1 ≤ ∫ x : ℝ, |x|^3 ∂μ := by
  have hi : Integrable (fun x : ℝ => |x|^3) μ := by simpa [Real.norm_eq_abs] using h3.integrable_norm_pow'
  have hi2 : Integrable (fun x : ℝ => x^2) μ := Integrable.of_integral_ne_zero (by rw [h2]; norm_num)
  have hl := integral_mono (hi2.const_mul (3:ℝ)) ((integrable_const (1:ℝ)).add (hi.const_mul (2:ℝ))) (fun (x:ℝ) => by
    change 3*x^2 ≤ 1+2*|x|^3
    have hh := mul_nonneg (sq_nonneg (|x|-1)) (show 0 ≤ 2*|x|+1 by positivity)
    nlinarith [sq_abs x])
  simp only [integral_add (integrable_const _) (hi.const_mul _), Pi.add_apply, integral_const_mul,
    h2, integral_const, probReal_univ, smul_eq_mul, one_mul] at hl
  linarith

lemma expTaylor (v : ℝ) (hv : 0 ≤ v) : |Real.exp (-v) - (1-v)| ≤ v^2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (-v)])]
  rw [sub_le_iff_le_add, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have h : 0 ≤ 1-v+v^2 := by nlinarith [sq_nonneg (v-1/2)]
  calc
    1 ≤ (1-v+v^2)*(1+v) := by nlinarith [pow_nonneg hv 3]
    _ ≤ _ := by
      rw [show v^2+(1-v) = 1-v+v^2 by ring]
      exact mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp v) h

lemma decay (f : ℝ → ℂ) (b : ℝ) (hb : 1 ≤ b)
    (h : ∀ u ≥ 0, ‖f u - (1 - (u:ℂ)^2/2)‖ ≤ b*u^3/6)
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.sqrt n/(2*b)) :
    ‖f ((Real.sqrt n)⁻¹*t)^n - (Real.exp (-t^2/2):ℝ)‖ ≤
      (b/Real.sqrt n)*t^3*Real.exp (-t^2/6) := by
  let s := Real.sqrt n
  let u := s⁻¹*t
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hss : s^2 = n := Real.sq_sqrt (by positivity)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hut : u*s = t := by dsimp [u]; field_simp
  have hu' : b*u ≤ 1/2 := by
    have h1 := (le_div_iff₀ (show 0 < 2*b by linarith)).mp ht'
    apply le_of_mul_le_mul_right _ hs
    calc b*u*s = t*(2*b)/2 := by rw [mul_assoc, hut]; ring
         _ ≤ (1/2)*s := by linarith
  have hhalf : u ≤ 1/2 := (le_mul_of_one_le_left hu hb).trans hu'
  have hz : 0 ≤ 1-u^2/2 := by nlinarith
  have hnorm : ‖(1 - (u:ℂ)^2/2)‖ = 1-u^2/2 := by
    rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_div, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
  let v := -u^2/2
  let r := Real.exp (-u^2/3)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hf : ‖f u‖ ≤ r := calc
    _ ≤ ‖f u - (1 - (u:ℂ)^2/2)‖ + ‖(1 - (u:ℂ)^2/2)‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 - u^2/3 := by
      rw [hnorm]
      have hh := mul_le_mul_of_nonneg_right hu' (sq_nonneg u)
      nlinarith [h u hu]
    _ ≤ _ := by dsimp [r]; linarith [Real.add_one_le_exp (-u^2/3)]
  have hg : ‖(Real.exp v : ℂ)‖ ≤ r := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by dsimp [v]; nlinarith)
  have he : ‖f u - (Real.exp v : ℂ)‖ ≤ b*u^3 := by
    refine (norm_sub_le_norm_sub_add_norm_sub (f u) (1 - (u:ℂ)^2/2) (Real.exp v : ℂ)).trans ?_
    have hh : ‖(1 - (u:ℂ)^2/2) - (Real.exp v : ℂ)‖ ≤ (u^2/2)^2 := by
      have hcast : (1 - (u:ℂ)^2/2) - (Real.exp v : ℂ) = ((1-u^2/2-Real.exp v : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_real, Real.norm_eq_abs, abs_sub_comm]
      simpa [v, neg_div] using expTaylor (u^2/2) (by positivity)
    have hu4 := mul_le_mul_of_nonneg_left hhalf (pow_nonneg hu 3)
    have hbu := mul_le_mul_of_nonneg_right hb (pow_nonneg hu 3)
    nlinarith [h u hu, hh]
  cases n with
  | zero => omega
  | succ k =>
    have hk : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hkn : (k+1:ℝ)/2 ≤ k := by linarith
    push_cast at hss
    have hu2 : u^2*(k+1:ℝ) = t^2 := by rw [← hss, ← mul_pow, hut]
    have hnrm : (Real.exp v : ℂ)^(k+1) = (Real.exp (-t^2/2):ℝ) := by
      rw [← ofReal_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      dsimp [v]
      linarith [hu2]
    have hR : r^k ≤ Real.exp (-t^2/6) := by
      dsimp [r]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hkn (sq_nonneg u)
      nlinarith [hu2]
    have halg : (k+1:ℝ)*(b*u^3) = (b/s)*t^3 := by
      rw [← hss, ← hut]
      field_simp
    change ‖f u^(k+1) - _‖ ≤ _
    rw [← hnrm]
    refine (powdiff hr hf hg k).trans ?_
    calc
      _ ≤ (k+1:ℝ)* Real.exp (-t^2/6) * (b*u^3) := by gcongr
      _ = _ := by linear_combination Real.exp (-t^2/6) * halg

lemma reduce {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (Z : Fin n → Ω → ℝ) (j : Fin n)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hd : ∀ i, IdentDistrib (Z i) (Z j) P P)
    (h1 : Integrable (Z j) P)
    (h3 : Integrable (fun w => |Z j w - ∫ x, Z j x ∂P|^3) P)
    (hv : 0 < variance (Z j) P) :
    let m := ∫ x, Z j x ∂P
    let s := Real.sqrt (variance (Z j) P)
    let μ := P.map (fun w => (Z j w - m)/s)
    let T := fun w => ((∑ i, Z i w) - (n:ℝ)*m)/(Real.sqrt n*s)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure (P.map T) ∧ Integrable (id : ℝ → ℝ) (P.map T) ∧
       MemLp (id : ℝ → ℝ) 3 μ ∧ (∫ x : ℝ, x ∂μ) = 0 ∧ (∫ x : ℝ, x^2 ∂μ) = 1 ∧
       (∫ x : ℝ, |x|^3 ∂μ) = (∫ w, |Z j w-m|^3 ∂P)/s^3 ∧
       ∀ t, charFun (P.map T) t = (charFun μ ((Real.sqrt n)⁻¹*t))^n := by
  dsimp only
  let m := ∫ x, Z j x ∂P
  let s := Real.sqrt (variance (Z j) P)
  have hs : 0 < s := Real.sqrt_pos.mpr hv
  let Y (i : Fin n) (w : Ω) := (Z i w-m)/s
  have hY (i : Fin n) : Measurable (Y i) := by dsimp [Y]; fun_prop
  let T := fun w => ((∑ i, Z i w) - (n:ℝ)*m)/(Real.sqrt n*s)
  have hT : Measurable T := by dsimp [T]; fun_prop
  let μ := P.map (Y j)
  change IsProbabilityMeasure μ ∧ IsProbabilityMeasure (P.map T) ∧ _
  refine ⟨Measure.isProbabilityMeasure_map (hY j).aemeasurable, Measure.isProbabilityMeasure_map hT.aemeasurable, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Integrable (id : ℝ → ℝ) (P.map T)
    apply (integrable_map_measure (by fun_prop) hT.aemeasurable).2
    exact ((integrable_finsetSum _ fun i _ => (hd i).symm.integrable_snd h1).sub (integrable_const _)).div_const _
  · have h : Integrable (fun w => |Y j w|^3) P := by
      simp only [Y, abs_div, div_pow]
      exact h3.div_const _
    have h' : Integrable (fun x : ℝ => ‖(id x : ℝ)‖^3) μ := by
      apply (integrable_map_measure (by fun_prop) (hY j).aemeasurable).2
      simpa [Function.comp_def, Real.norm_eq_abs] using h
    exact (integrable_norm_rpow_iff (by fun_prop) (by norm_num : (3:ℝ≥0∞) ≠ 0) (by simp)).1 (by simpa using h')
  · change (∫ x : ℝ, x ∂P.map (Y j)) = 0
    rw [integral_map (hY j).aemeasurable (by fun_prop)]
    simp only [Y, integral_div]
    rw [integral_sub h1 (integrable_const m)]
    simp [m]
  · change (∫ x : ℝ, x^2 ∂P.map (Y j)) = 1
    rw [integral_map (hY j).aemeasurable (by fun_prop)]
    simp only [Y, div_pow, integral_div]
    rw [Real.sq_sqrt hv.le, ← variance_eq_integral (hm j).aemeasurable, div_self hv.ne']
  · change (∫ x : ℝ, |x|^3 ∂P.map (Y j)) = _
    rw [integral_map (hY j).aemeasurable (by fun_prop)]
    simp only [Y, abs_div, abs_of_pos hs, div_pow, integral_div]
    rfl
  · intro t
    change charFun (P.map T) t = (charFun μ ((Real.sqrt n)⁻¹*t))^n
    have he : T = fun w => (Real.sqrt n)⁻¹ * ∑ i, Y i w := by
      funext w
      simp only [T, Y, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hii : iIndepFun Y P := hi.comp (fun _ z => (z-m)/s) (by intro i; fun_prop)
    have hdd (i : Fin n) : P.map (Y i) = μ := ((hd i).comp (u := fun z => (z-m)/s) (by fun_prop)).map_eq
    rw [he, charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun i _ => (hY i).aemeasurable),
      hii.charFun_map_fun_sum_eq_prod (fun i => (hY i).aemeasurable)]
    simp [hdd]

lemma core (R : ℝ) (hR : 0 < R) (hcore : 3*M/4 ≤ ∫ z in Icc (-R) R, K z)
    (μ η : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (hη : Integrable (id : ℝ → ℝ) η)
    (h3 : MemLp (id : ℝ → ℝ) 3 μ) (h0 : (∫ x : ℝ, x ∂μ) = 0) (h2 : (∫ x : ℝ, x^2 ∂μ) = 1)
    (n : ℕ) (hn : 0 < n) (hch : ∀ t, charFun η t = (charFun μ ((Real.sqrt n)⁻¹*t))^n) (x : ℝ) :
    let b := ∫ x : ℝ, |x|^3 ∂μ
    |cdf η x-cdf (gaussianReal 0 1) x| ≤ (1+2*J/M+8*L*R)*(b/Real.sqrt n) := by
  dsimp only
  let b := ∫ x : ℝ, |x|^3 ∂μ
  have hb : 1 ≤ b := momOne μ h3 h2
  have hb0 : 0 < b := by linarith
  have hL : 0 ≤ L := by unfold L; positivity
  have hJ : 0 ≤ J := integral_nonneg (fun _ => by positivity)
  have hC : 1 ≤ 1+2*J/M+8*L*R := by
    have h1 : 0 ≤ 2*J/M := by positivity [Mpos.le]
    have h2' : 0 ≤ 8*L*R := by positivity
    linarith
  have htr (x : ℝ) : |cdf η x-cdf (gaussianReal 0 1) x| ≤ 1 := abs_le.mpr
    ⟨by linarith [cdf_nonneg η x, cdf_le_one (gaussianReal 0 1) x],
      by linarith [cdf_le_one η x, cdf_nonneg (gaussianReal 0 1) x]⟩
  by_cases h : 2 ≤ n
  · let s := Real.sqrt n
    have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    let T := s/(2*b)
    have hT : 0 < T := by dsimp [T]; positivity
    have hν : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
    have hdec (u : ℝ) (hu : u ∈ Icc 0 T) : ‖charFun η u-charFun (gaussianReal 0 1) u‖ ≤ (b/s)*u^3*Real.exp (-u^2/6) := by
      have hc : charFun (gaussianReal 0 1) u = (Real.exp (-u^2/2) : ℂ) := by
        rw [charFun_gaussianReal, ofReal_exp]
        push_cast
        simp [neg_div]
      rw [hch, hc]
      exact decay (charFun μ) b hb (taylor μ h3 h0 h2) h hu.1 hu.2
    have hsmo (x : ℝ) := smoothBound η (gaussianReal 0 1) hη hν T (b/s) x hT (by positivity) hdec
    have hfin := smoothing R hR hcore (cdf η) (cdf (gaussianReal 0 1)) (monotone_cdf _) (monotone_cdf _) L hL htr gaussianLip T (b/s*J) hT hsmo x
    refine hfin.trans ?_
    change 2*(b/s*J)/M+4*L*R/T ≤ _
    rw [show 2*(b/s*J)/M+4*L*R/T = (2*J/M+8*L*R)*(b/s) by dsimp only [T]; field_simp [hs.ne', hb0.ne']; ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  · have he : n = 1 := by omega
    simpa [he] using (htr x).trans ((le_mul_of_one_le_right (by linarith : 0 ≤ 1+2*J/M+8*L*R) hb).trans' hC)
end OMA.BE

open OMA.BE

theorem OMA.solution : type_of% @OMA.S_mo_154666.main := by
  obtain ⟨R,hR,hcore⟩ := coreMass
  have hJ : 0 ≤ J := integral_nonneg (fun _ => by positivity)
  have hL : 0 ≤ L := by unfold L; positivity
  let C := 1+2*J/M+8*L*R
  have hC : 0 < C := by dsimp [C]; positivity [Mpos.le]
  refine ⟨C, hC, ?_⟩
  intro Ω m P hP X
  dsimp only
  intro hm hi hd h1 h2 h3 hv n x
  let j : Fin n.val := ⟨0, n.pos⟩
  have hii : iIndepFun (X n) P := hi.precomp (g := fun (i : Fin n.val) => Sigma.mk n i) (by intro i k h; cases h; rfl)
  obtain ⟨ha,hb,hc,hd',he,hf,hg,hh⟩ := OMA.BE.reduce P (X n) j (hm n) hii (hd n) (h1 n) (h3 n) (hv n)
  letI := ha
  letI := hb
  have hh' := core R hR hcore _ _ hc hd' he hf n.val n.pos hh x
  dsimp only at hh'
  rw [hg] at hh'
  unfold moment
  change _ ≤ C * (∫ w, |X n j w - ∫ x, X n j x ∂P|^3 ∂P) / _
  convert hh' using 1
  change _ = C * ((_ / (Real.sqrt (variance (X n j) P))^3) / Real.sqrt (n.val : ℝ))
  ring
