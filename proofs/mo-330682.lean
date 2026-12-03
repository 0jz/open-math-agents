import OMAStatements.S_mo_330682
import Mathlib

open MeasureTheory Set Filter
open scoped MeasureTheory Topology

private lemma regCount (F : ℝ → ℝ) (h : Continuous (deriv F)) (hF : Differentiable ℝ F) :
    (Set.Countable {x : ℝ | F x = 0 ∧ deriv F x ≠ 0}) := by
  classical
  let S (p : ℚ × ℚ) := if InjOn F (Ioo (p.1 : ℝ) (p.2 : ℝ)) then Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ F ⁻¹' {0} else ∅
  have hS (p : ℚ × ℚ) : (S p).Countable := by
    dsimp [S]
    split_ifs with hi
    · apply Set.Subsingleton.countable
      intro u hu v hv
      exact hi hu.1 hv.1 (hu.2.trans hv.2.symm)
    · exact countable_empty
  apply (Set.countable_iUnion hS).mono
  intro z hz
  have aux (U : Set ℝ) (hU : IsOpen U) (hzU : z ∈ U) (hi : ∀ p q : ℝ, Ioo p q ⊆ U → InjOn F (Ioo p q)) : z ∈ ⋃ p, S p := by
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hzU)
    obtain ⟨l', hl', hlz⟩ := exists_rat_btwn hlr.1
    obtain ⟨r', hzr, hr'⟩ := exists_rat_btwn hlr.2
    apply mem_iUnion.mpr ⟨(l',r'), ?_⟩
    have hinj := hi l' r' (fun t ht => hsub ⟨hl'.trans ht.1, ht.2.trans hr'⟩)
    simpa [S, hinj] using (show z ∈ Ioo (l' : ℝ) (r' : ℝ) ∩ F ⁻¹' {0} from ⟨⟨hlz,hzr⟩, hz.1⟩)
  rcases lt_or_gt_of_ne hz.2 with hn | hp
  · apply aux _ (isOpen_lt h continuous_const) hn
    intro p q hs
    exact (strictAntiOn_of_deriv_neg (convex_Ioo p q) hF.continuous.continuousOn (fun t ht => hs (interior_subset ht))).injOn
  · apply aux _ (isOpen_lt continuous_const h) hp
    intro p q hs
    exact (strictMonoOn_of_deriv_pos (convex_Ioo p q) hF.continuous.continuousOn (fun t ht => hs (interior_subset ht))).injOn

private lemma absBound (F : ℝ → ℝ) (hF : Differentiable ℝ F) (x : ℝ) : |deriv (fun t => |F t|) x| ≤ |deriv F x| := by
  rcases lt_trichotomy (F x) 0 with hn | hz | hp
  · have he : (fun t => |F t|) =ᶠ[𝓝 x] fun t => -F t := (hF x).continuousAt.eventually_lt_const hn |>.mono fun t ht => abs_of_neg ht
    rw [he.deriv_eq, deriv.fun_neg, abs_neg]
  · have hm : IsLocalMin (fun t => |F t|) x := by
      filter_upwards with t
      simp [hz]
    simp [hm.deriv_eq_zero]
  · have he : (fun t => |F t|) =ᶠ[𝓝 x] F := (hF x).continuousAt.eventually_const_lt hp |>.mono fun t ht => abs_of_pos ht
    rw [he.deriv_eq]

private lemma zero_dom {F G : ℝ → ℝ} {x : ℝ} (h : HasDerivAt F 0 x) (hx : F x = 0) (hg : ∀ t, |G t| ≤ |F t|) : HasDerivAt G 0 x := by
  have hgx : G x = 0 := abs_nonpos_iff.mp (by simpa [hx] using hg x)
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hb : ∀ᶠ t in 𝓝[≠] x, ‖slope G x t‖ ≤ ‖slope F x t‖ := by
    filter_upwards with t
    simpa [slope_def_field, hgx, hx, Real.norm_eq_abs, abs_div] using (div_le_div_of_nonneg_right (hg t) (abs_nonneg (t-x)))
  exact squeeze_zero_norm' hb (by simpa using h.norm)

private lemma goodAbs (F : ℝ → ℝ) (h : ContDiff ℝ 2 F) (z : ℝ)
    (hg : F z = 0 → deriv F z = 0 ∧ deriv (deriv F) z = 0) :
    DifferentiableAt ℝ (fun t => |F t|) z ∧ DifferentiableAt ℝ (deriv (fun t => |F t|)) z := by
  have dF := h.differentiable (by norm_num)
  have dF' : ContDiff ℝ 1 (deriv F) := h.deriv'
  rcases lt_trichotomy (F z) 0 with hn | hz | hp
  · have he : (fun t => |F t|) =ᶠ[𝓝 z] fun t => -F t := (dF z).continuousAt.eventually_lt_const hn |>.mono fun t ht => abs_of_neg ht
    have he' : (fun t => deriv (fun u => |F u|) t) =ᶠ[𝓝 z] (fun t => deriv (fun u => -F u) t) := he.deriv
    have hd : deriv (fun u => -F u) = fun u => -deriv F u := by
      funext u
      rw [deriv.fun_neg]
    constructor
    · exact (dF z).neg.congr_of_eventuallyEq he
    · apply DifferentiableAt.congr_of_eventuallyEq _ he'
      rw [hd]
      exact (dF'.differentiable (by norm_num) z).neg
  · obtain ⟨h1,h2⟩ := hg hz
    constructor
    · apply HasDerivAt.differentiableAt (f' := 0)
      exact zero_dom (by simpa [h1] using (dF z).hasDerivAt) hz (by simp)
    · apply HasDerivAt.differentiableAt (f' := 0)
      exact zero_dom (by simpa [h2] using (dF'.differentiable (by norm_num) z).hasDerivAt) h1 (absBound F dF)
  · have he : (fun t => |F t|) =ᶠ[𝓝 z] F := (dF z).continuousAt.eventually_const_lt hp |>.mono fun t ht => abs_of_pos ht
    have he' : (fun t => deriv (fun u => |F u|) t) =ᶠ[𝓝 z] (fun t => deriv F t) := he.deriv
    constructor
    · exact (dF z).congr_of_eventuallyEq he
    · apply DifferentiableAt.congr_of_eventuallyEq _ he'
      exact dF'.differentiable (by norm_num) z

theorem OMA.solution : type_of% @OMA.S_mo_330682.main := by
  classical
  intro n f hf hpos hint hLip x a c hc
  let A := fun z : ℝ => Real.exp (Real.log (f (x+c*z)) - Real.log (f x))
  let B := fun y : Fin n → ℝ => Real.exp (∑ i, (Real.log (f (y i)) - Real.log (f (a i))))
  let F := fun y z => A z * B y - 1
  have hfne : ∀ t, f t ≠ 0 := fun t => (hpos t).ne'
  have hlog : ContDiff ℝ 3 (fun t => Real.log (f t)) := hf.log hfne
  have hA : ContDiff ℝ 3 A := by
    dsimp [A]
    fun_prop (disch := aesop)
  have hB : Continuous B := by
    have hfcont := hf.continuous
    have hlogc : Continuous (fun t => Real.log (f t)) := hlog.continuous
    dsimp [B]
    fun_prop (disch := aesop)
  have ha1 : ContDiff ℝ 2 (deriv A) := hA.deriv'
  have ha2 : ContDiff ℝ 1 (deriv (deriv A)) := ha1.deriv'
  have hF (y) : ContDiff ℝ 3 (F y) := (hA.mul contDiff_const).sub contDiff_const
  have d1 (y) : deriv (F y) = fun z => deriv A z * B y := by
    funext z
    exact (((hA.differentiable (by norm_num) z).hasDerivAt.mul_const (B y)).sub_const 1).deriv
  have d2 (y) : deriv (deriv (F y)) = fun z => deriv (deriv A) z * B y := by
    rw [d1]
    funext z
    exact ((ha1.differentiable (by norm_num) z).hasDerivAt.mul_const (B y)).deriv
  let N : Set (ℝ × (Fin n → ℝ)) := {p | (F p.2 p.1 = 0 ∧ deriv (F p.2) p.1 ≠ 0) ∨ (deriv (F p.2) p.1 = 0 ∧ deriv (deriv (F p.2)) p.1 ≠ 0)}
  have h0 : Continuous (fun p : ℝ × (Fin n → ℝ) => F p.2 p.1) := ((hA.continuous.comp continuous_fst).mul (hB.comp continuous_snd)).sub continuous_const
  have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) => deriv (F p.2) p.1) := by
    simp only [d1]
    exact (ha1.continuous.comp continuous_fst).mul (hB.comp continuous_snd)
  have h2 : Continuous (fun p : ℝ × (Fin n → ℝ) => deriv (deriv (F p.2)) p.1) := by
    simp only [d2]
    exact (ha2.continuous.comp continuous_fst).mul (hB.comp continuous_snd)
  have hm : MeasurableSet N := ((isClosed_eq h0 continuous_const).measurableSet.inter (isClosed_eq h1 continuous_const).measurableSet.compl).union ((isClosed_eq h1 continuous_const).measurableSet.inter (isClosed_eq h2 continuous_const).measurableSet.compl)
  refine ⟨N,hm,?_,?_⟩
  · rw [Measure.prod_apply_symm hm]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards with y
    have hf1 : ContDiff ℝ 2 (deriv (F y)) := (hF y).deriv'
    have hz1 := (regCount (F y) hf1.continuous ((hF y).differentiable (by norm_num))).measure_zero volume
    have hz2 := (regCount (deriv (F y)) (hf1.continuous_deriv (by norm_num)) (hf1.differentiable (by norm_num))).measure_zero volume
    exact measure_union_null hz1 hz2
  · intro p hp
    have g := goodAbs (F p.2) ((hF p.2).of_le (by norm_num)) p.1 (by
      change ¬ ((_ ∧ _) ∨ (_ ∧ _)) at hp
      push Not at hp
      intro hz
      exact ⟨hp.1 hz,hp.2 (hp.1 hz)⟩)
    simpa only [F,A,B,Real.exp_add] using g
