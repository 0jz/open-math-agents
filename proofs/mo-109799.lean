import OMAStatements.S_mo_109799

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set MeasureTheory Filter

namespace OMASard
universe u
lemma castlt (j : ℕ) : (j : WithTop ℕ∞) < (∞ : WithTop ℕ∞) :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)
lemma loc {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    (f : E → ℝ) (s : Set E) (h : ∀ x ∈ s, ∃ V ∈ 𝓝 x, volume (f '' (s ∩ V)) = 0) :
    volume (f '' s) = 0 := by
  apply measure_null_of_locally_null (μ := volume.toOuterMeasure.comap f)
  intro x hx
  obtain ⟨V, hV, hz⟩ := h x hx
  exact ⟨s ∩ V, inter_mem_nhdsWithin s hV, hz⟩
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma flat_bound {U Q : Set E} {f : E → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hQ : Convex ℝ Q) (hQU : Q ⊆ U) {k : ℕ} {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z ∈ Q, ‖iteratedFDeriv ℝ (k+1) f z‖ ≤ B)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hxflat : ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0) :
    ‖f y - f x‖ ≤ B * ‖y - x‖ ^ (k+1) := by
  have hb (d j : ℕ) (hj : j + d = k) : ∀ w ∈ Q,
      ‖iteratedFDeriv ℝ j f w - iteratedFDeriv ℝ j f x‖ ≤ B * ‖w - x‖ ^ (d+1) := by
    induction d generalizing j with
    | zero =>
      intro w hw
      have hjk : j = k := by omega
      subst j
      simpa [pow_one] using
        hQ.norm_image_sub_le_of_norm_fderiv_le
          (fun z hz => (hf.contDiffAt (hU.mem_nhds (hQU hz))).differentiableAt_iteratedFDeriv (castlt k))
          (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hB z hz) hx hw
    | succ d ih =>
      intro w hw
      have subQ := hQ.segment_subset hx hw
      have hm := (convex_segment x w).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hf.contDiffAt (hU.mem_nhds (hQU (subQ hz)))).differentiableAt_iteratedFDeriv (castlt j))
        (C := B * ‖w-x‖ ^ (d+1)) (fun z hz => by
          rw [norm_fderiv_iteratedFDeriv]
          have hz' := ih (j+1) (by omega) z (subQ hz)
          rw [hxflat (j+1) (by omega) (by omega), sub_zero] at hz'
          exact hz'.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hz) _) hB₀))
        (left_mem_segment ℝ x w) (right_mem_segment ℝ x w)
      simpa [pow_succ, mul_assoc] using hm
  have h0 := hb k 0 (by omega) y hy
  have hev := (iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f x).le_opNorm (fun i => Fin.elim0 i)
  exact (by simpa using hev : ‖f y - f x‖ ≤ ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f x‖).trans h0

lemma flat_null [FiniteDimensional ℝ E] {U : Set E} {f : E → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) (hk : Module.finrank ℝ E ≤ k) :
    volume (f '' {x ∈ U | ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0}) = 0 := by
  let S := {x ∈ U | ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0}
  have hbnd : dimH (f '' S) ≤ dimH S / (↑((k+1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    apply dimH_image_le_of_locally_holder_on (by positivity)
    intro x hx
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx.1)
    let Q := Metric.closedBall x (r/2)
    have hQU : Q ⊆ U := fun y hy => hrU (Metric.closedBall_subset_ball (half_lt_self hr) hy)
    have hcont : ContinuousOn (iteratedFDeriv ℝ (k+1) f) Q := by
      apply (hf.continuousOn_iteratedFDerivWithin (m := k+1) (castlt (k+1)).le hU.uniqueDiffOn).mono hQU |>.congr
      intro y hy
      exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
        ((hf.contDiffAt (hU.mem_nhds (hQU hy))).of_le (castlt (k+1)).le) (hQU hy)).symm
    obtain ⟨B, hB⟩ := (isCompact_closedBall x (r/2)).exists_bound_of_continuousOn hcont
    refine ⟨NNReal.mk (max 0 B) (le_max_left _ _), S ∩ Q,
      inter_mem_nhdsWithin S (Metric.closedBall_mem_nhds _ (half_pos hr)), ?_⟩
    intro y hy z hz
    have hh := flat_bound hU hf (convex_closedBall x (r/2)) hQU (le_max_left 0 B)
      (fun u hu => (hB u hu).trans (le_max_right _ _)) hz.2 hy.2 hz.1.2
    have hh' := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul (le_max_left 0 B), ← Real.rpow_natCast,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)] at hh'
    simpa [edist_dist, dist_eq_norm, ENNReal.ofReal_eq_coe_nnreal] using hh'
  have hs : dimH S ≤ (k : ℝ≥0∞) :=
    (dimH_mono (subset_univ S)).trans (by simpa [Real.dimH_univ_eq_finrank] using hk)
  rw [← hausdorffMeasure_real]
  apply hausdorffMeasure_of_dimH_lt (d := 1)
  simp only [ENNReal.coe_one]
  refine hbnd.trans_lt ?_
  rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  exact hs.trans_lt (by exact_mod_cast (Nat.lt_succ_self k))

lemma iter_smooth {U : Set E} {f : E → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j f) U := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hf
  | succ j ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (ih.fderiv_of_isOpen hU (by change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞); rw [← WithTop.coe_add, top_add]))
lemma exists_w {U : Set E} {f : E → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ)
    {x : E} (hx : x ∈ U) (hn : iteratedFDeriv ℝ (j+1) f x ≠ 0) :
    ∃ w : E → ℝ, ContDiffOn ℝ ∞ w U ∧ fderiv ℝ w x ≠ 0 ∧
      ∀ y : E, iteratedFDeriv ℝ j f y = 0 → w y = 0 := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : Fin (j+1) → E, iteratedFDeriv ℝ (j+1) f x a ≠ 0 := by
    by_contra! h
    apply hn
    ext a
    exact h a
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ (Fin.tail a)
  let w := L ∘ iteratedFDeriv ℝ j f
  have hw : ContDiffOn ℝ ∞ w U := L.contDiff.comp_contDiffOn (iter_smooth hU hf j)
  refine ⟨w,hw,?_,fun y hy => by simp [w,hy]⟩
  have hd := ((iter_smooth hU hf j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have he := (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  change fderiv ℝ w x = _ at he
  intro h
  have h0 := congrArg (fun D : E →L[ℝ] ℝ => D (a 0)) (he.symm.trans h)
  apply ha
  rw [iteratedFDeriv_succ_apply_left]
  exact h0

variable [FiniteDimensional ℝ E]
lemma slice {w : E → ℝ} {U : Set E} (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    {x : E} (hx : x ∈ U) (hn : fderiv ℝ w x ≠ 0) :
    ∃ (V : Set E), V ∈ 𝓝 x ∧ ∃ (K : Submodule ℝ E) (W : Set K) (q : K → E),
      Module.finrank ℝ K < Module.finrank ℝ E ∧ IsOpen W ∧ ContDiffOn ℝ ∞ q W ∧
      MapsTo q W U ∧ (∀ y ∈ V, w y = w x → y ∈ q '' W) := by
  classical
  let L := fderiv ℝ w x
  let K := LinearMap.ker L.toLinearMap
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  let u := (L v)⁻¹ • v
  have hu : L u = 1 := by simp [u, smul_eq_mul, hv]
  let P : E →ₗ[ℝ] K := (LinearMap.id - (LinearMap.id.smulRight u).comp L.toLinearMap).codRestrict K (by
    intro z
    change L (z - L z • u) = 0
    simp [hu, smul_eq_mul])
  let D := L.prod P.toContinuousLinearMap
  have Dl (z : E) : (D z).1 • u + (D z).2.1 = z := by
    change L z • u + (z - L z • u) = z
    abel
  have Dr (p : ℝ × K) : D (p.1 • u + p.2.1) = p := by
    have hz : L p.2.1 = 0 := p.2.2
    have ha : L (p.1 • u + p.2.1) = p.1 := by simp [hu, hz, smul_eq_mul]
    apply Prod.ext ha
    apply Subtype.ext
    change p.1 • u + p.2.1 - L (p.1 • u + p.2.1) • u = p.2.1
    rw [ha, add_sub_cancel_left]
  have hDi : Function.Injective D.toLinearMap := by
    intro a b hab
    change D a = D b at hab
    rw [← Dl a, ← Dl b, hab]
  let A := (LinearEquiv.ofBijective D.toLinearMap ⟨hDi, fun p => ⟨_, Dr p⟩⟩).toContinuousLinearEquiv
  have hdim : Module.finrank ℝ K < Module.finrank ℝ E := by
    have h := A.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self] at h
    omega
  let g := fun z : E => (w z, P.toContinuousLinearMap z)
  have hg : ContDiffOn ℝ ∞ g U := hw.prodMk P.toContinuousLinearMap.contDiff.contDiffOn
  have hd : HasFDerivAt g A.toContinuousLinearMap x :=
    ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.prodMk P.toContinuousLinearMap.hasFDerivAt
  have hc := hg.contDiffAt (hU.mem_nhds hx)
  let e := hc.toOpenPartialHomeomorph g hd (by simp)
  have ex : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have ec : (e : E → ℝ × K) = g := hc.toOpenPartialHomeomorph_coe hd (by simp)
  let V := e.source ∩ (U ∩ (fderiv ℝ g) ⁻¹' range ContinuousLinearEquiv.toContinuousLinearMap)
  have hV : IsOpen V := e.open_source.inter ((hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen)
  have xv : x ∈ V := ⟨ex, hx, ⟨A, hd.fderiv.symm⟩⟩
  let k : K → ℝ × K := fun z => (w x,z)
  let W := k ⁻¹' (e.target ∩ e.symm ⁻¹' V)
  have hk : ContDiff ℝ ∞ k := contDiff_const.prodMk contDiff_id
  have wo : IsOpen W := (e.continuousOn_symm.isOpen_inter_preimage e.open_target hV).preimage hk.continuous
  have hs : ContDiffOn ℝ ∞ e.symm (e.target ∩ e.symm ⁻¹' V) := by
    intro p hp
    have hv' : e.symm p ∈ V := hp.2
    obtain ⟨B, hB⟩ := hv'.2.2
    have hgp := hg.contDiffAt (hU.mem_nhds hv'.2.1)
    have hdp := (hgp.differentiableAt (by simp)).hasFDerivAt
    rw [← hB, ← ec] at hdp
    rw [← ec] at hgp
    exact (e.contDiffAt_symm hp.1 hdp hgp).contDiffWithinAt
  refine ⟨V, hV.mem_nhds xv, K, W, e.symm ∘ k, hdim, wo,
    hs.comp hk.contDiffOn (fun _ hz => hz), fun _ hz => hz.2.2.1, ?_⟩
  intro y hy heq
  have hh : k (e y).2 = e y := by
    apply Prod.ext
    · change w x = (e y).1
      rw [show (e y).1 = w y from congrArg Prod.fst (congrFun ec y), heq]
    · rfl
  refine ⟨(e y).2, ?_, ?_⟩
  · change k (e y).2 ∈ e.target ∩ e.symm ⁻¹' V
    rw [hh]
    refine ⟨e.map_source hy.1, ?_⟩
    change e.symm (e y) ∈ V
    rwa [e.left_inv hy.1]
  · change e.symm (k (e y).2) = y
    rw [hh, e.left_inv hy.1]
end

set_option maxHeartbeats 600000 in
lemma sard (k : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hk : Module.finrank ℝ E = k) {U : Set E} {f : E → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0 := by
  classical
  induction k using Nat.strong_induction_on generalizing E with
  | h k ih =>
    let S := {x ∈ U | ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0}
    let T := fun j : ℕ => {x ∈ U | fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ j f x = 0 ∧ iteratedFDeriv ℝ (j+1) f x ≠ 0}
    have hSt (j : ℕ) : volume (f '' T j) = 0 := by
      apply loc
      intro x hx
      obtain ⟨w,hw,hw',hwy⟩ := exists_w hU hf j hx.1 hx.2.2.2
      obtain ⟨V,hV,K,W,q,hK,hW,hq,hqU,hqy⟩ := slice hU hw hx.1 hw'
      have hF : ContDiffOn ℝ ∞ (f ∘ q) W := hf.comp hq hqU
      have hnull := ih (Module.finrank ℝ K) (hk ▸ hK) K rfl hW hF
      refine ⟨V,hV,measure_mono_null ?_ hnull⟩
      rintro p ⟨y,⟨hy,hyV⟩,rfl⟩
      obtain ⟨z,hz,rfl⟩ := hqy y hyV ((hwy y hy.2.2.1).trans (hwy x hx.2.2.1).symm)
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      have hfd := ((hf.contDiffAt (hU.mem_nhds (hqU hz))).differentiableAt (by simp)).hasFDerivAt
      have hqd := ((hq.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      rw [(hfd.comp z hqd).fderiv, hy.2.1, ContinuousLinearMap.zero_comp]
    apply measure_mono_null (t := f '' S ∪ ⋃ j, f '' T j) _ (measure_union_null (flat_null hU hf k hk.le) (measure_iUnion_null hSt))
    rintro p ⟨x, ⟨hx, hd⟩, rfl⟩
    by_cases hh : x ∈ S
    · exact Or.inl ⟨x,hh,rfl⟩
    · right
      have hex : ∃ j : ℕ, 1 ≤ j ∧ iteratedFDeriv ℝ j f x ≠ 0 := by
        by_contra! h
        exact hh ⟨hx, fun j hj _ => h j hj⟩
      let j := Nat.find hex
      have hspec : 1 ≤ j ∧ iteratedFDeriv ℝ j f x ≠ 0 := Nat.find_spec hex
      have h1 : iteratedFDeriv ℝ 1 f x = 0 := by ext v; simp [iteratedFDeriv_one_apply, hd]
      have hj : 1 < j := by
        by_contra! H
        have e : j = 1 := by omega
        exact hspec.2 (e.symm ▸ h1)
      have hva : iteratedFDeriv ℝ (j-1) f x = 0 := by
        by_contra hn
        exact Nat.find_min hex (show j-1 < j by omega) ⟨by omega, hn⟩
      have hvb : iteratedFDeriv ℝ (j-1+1) f x ≠ 0 := by rw [show j-1+1=j by omega]; exact hspec.2
      exact mem_iUnion.mpr ⟨j-1,x,⟨hx,hd,hva,hvb⟩,rfl⟩
end OMASard

namespace OMAChart
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace M] [ChartedSpace E M]
lemma inject_imm {f : M → F} (hf : Manifold.IsImmersion 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (x : M) :
    Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) := by
  obtain ⟨G, _, _, h⟩ := hf
  have h := h x
  let c := h.domChart
  let d := h.codChart
  let L : E →L[ℝ] F := h.equiv.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] G))
  have hc : x ∈ c.source := h.mem_domChart_source
  have hd : f x ∈ d.source := h.mem_codChart_source
  have Hc : OpenPartialHomeomorph.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) c := by
    constructor
    · simpa using (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp)
    · simpa using (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp)
  have Hd : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,F) d (f x) := by
    have H : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ d d.source := by
      simpa using contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
    exact ((H _ hd).contMDiffAt (d.open_source.mem_nhds hd)).mdifferentiableAt (by simp)
  have hcD := ((Hc.1 _ hc).mdifferentiableAt (c.open_source.mem_nhds hc)).hasMFDerivAt
  have hdD := Hd.hasMFDerivAt
  have hfD := (h.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hh : (d ∘ f) =ᶠ[𝓝 x] (L ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hc] with y hy
    have ht : c y ∈ (h.domChart.extend 𝓘(ℝ,E)).target := by simpa [c] using c.map_source hy
    have H := h.writtenInCharts ht
    have H' : d (f (c.symm (c y))) = L (c y) := by simpa [c,d,L, Function.comp_def] using H
    simpa only [c.left_inv hy, Function.comp_apply] using H'
  have hleft := (hdD.comp x hfD).mfderiv
  have hright := ((L.hasFDerivAt.hasMFDerivAt.comp x hcD).congr_of_eventuallyEq hh).mfderiv
  have he := hleft.symm.trans hright
  intro a b hab
  apply (Hc.mfderiv_bijective hc).injective
  have hab' := congrArg (fun y => mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d (f x) y) hab
  change (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d (f x) ∘SL mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) a =
    (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) d (f x) ∘SL mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) b at hab'
  rw [he] at hab'
  exact congrArg Prod.fst (h.equiv.injective hab')

variable [IsManifold 𝓘(ℝ,E) ∞ M]
lemma chart_diff {f : M → F} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (x : M) :
    ContDiffOn ℝ ∞ (f ∘ ⇑(extChartAt 𝓘(ℝ,E) x).symm) (extChartAt 𝓘(ℝ,E) x).target := by
  have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (f ∘ ⇑(extChartAt 𝓘(ℝ,E) x).symm) (extChartAt 𝓘(ℝ,E) x).target :=
    hf.contMDiffOn.comp (t := univ) (contMDiffOn_extChartAt_symm x) (fun _ _ => mem_univ _)
  exact contMDiffOn_iff_contDiffOn.mp h
lemma chart_deriv {f : M → F} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) {x y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ,E) x).source) :
    let e := extChartAt 𝓘(ℝ,E) x
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f y =
      (fderiv ℝ (f ∘ ⇑e.symm) (e y)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e y) := by
  dsimp only
  let e := extChartAt 𝓘(ℝ,E) x
  have hy' : y ∈ (chartAt E x).source := by simpa [e] using hy
  have hd := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ,E)) hy').hasMFDerivAt
  have h := ((chart_diff hf x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds (e.map_source hy))).differentiableAt (by simp)
  have hcomp : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,F) ((f ∘ ⇑e.symm) ∘ ⇑e) y _ := h.hasFDerivAt.hasMFDerivAt.comp y hd
  have heq : f =ᶠ[𝓝 y] (f ∘ ⇑e.symm) ∘ ⇑e := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    exact congrArg f (e.left_inv hz).symm
  exact (HasMFDerivAt.congr_of_eventuallyEq hcomp heq).mfderiv

lemma manifold_sard [SecondCountableTopology M] [FiniteDimensional ℝ E] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
    volume (f '' {x | mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x = 0}) = 0 := by
  apply OMASard.loc
  intro x _
  let e := extChartAt 𝓘(ℝ,E) x
  let g := f ∘ ⇑e.symm
  have hU : IsOpen e.target := isOpen_extChartAt_target x
  have hs := OMASard.sard _ E rfl hU (chart_diff hf x)
  refine ⟨e.source,extChartAt_source_mem_nhds (I := 𝓘(ℝ,E)) x,measure_mono_null ?_ hs⟩
  rintro p ⟨y,⟨hy,hy'⟩,rfl⟩
  refine ⟨e y,⟨e.map_source hy',?_⟩,?_⟩
  · have hd := chart_deriv hf hy'
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f y = (fderiv ℝ g (e y)).comp _ at hd
    ext v
    obtain ⟨w,rfl⟩ := (isInvertible_mfderiv_extChartAt hy').surjective v
    have z := congrArg (fun D : TangentSpace 𝓘(ℝ,E) y →L[ℝ] ℝ => D w) (hd.symm.trans hy)
    exact z
  · exact congrArg f (e.left_inv hy')
end OMAChart

namespace OMAGrad
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def vals (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ) : Set ℝ := {r | ∃ v : E, ‖A v‖ ≤ 1 ∧ r = ‖B v‖}
lemma zero_mem (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ) : 0 ∈ vals A B := ⟨0, by simp, by simp⟩
lemma bdd (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : E, c * ‖v‖ ≤ ‖A v‖) : BddAbove (vals A B) := by
  refine ⟨‖B‖ / c, ?_⟩
  rintro r ⟨v,hv,rfl⟩
  have h : ‖v‖ ≤ 1/c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using (hA v).trans hv)
  calc
    ‖B v‖ ≤ ‖B‖ * ‖v‖ := B.le_opNorm v
    _ ≤ ‖B‖ * (1/c) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖B‖ / c := by ring
lemma scale (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ) (v : E) {r : ℝ} (hr : 0 < r)
    (h : ‖A v‖ ≤ r) : ‖B v‖ / r ∈ vals A B := by
  refine ⟨r⁻¹ • v, ?_, ?_⟩
  · rw [map_smul, norm_smul]
    have hn : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg (inv_pos.mpr hr).le
    rw [hn, ← div_eq_inv_mul]
    exact (div_le_one hr).mpr h
  · rw [map_smul, norm_smul]
    have hn : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg (inv_pos.mpr hr).le
    rw [hn, div_eq_inv_mul]
lemma eq_sup [FiniteDimensional ℝ E] (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ) {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : E, c * ‖v‖ ≤ ‖A v‖) :
    sSup (vals A B) = sSup ((fun v : E => ‖B v‖ / max c ‖A v‖) '' Metric.closedBall 0 1) := by
  let R := fun v : E => ‖B v‖ / max c ‖A v‖
  let K := Metric.closedBall (0 : E) 1
  have hsub : R '' K ⊆ vals A B := by
    rintro r ⟨v, hv, rfl⟩
    exact scale A B v (hc.trans_le (le_max_left _ _)) (le_max_right _ _)
  have h0 : 0 ∈ K := by simp [K]
  have hne : (R '' K).Nonempty := ⟨R 0, 0, h0, rfl⟩
  refine le_antisymm (csSup_le ⟨0, zero_mem A B⟩ ?_) (csSup_le_csSup (bdd A B hc hA) hne hsub)
  rintro r ⟨v,hv,rfl⟩
  have hB := (bdd A B hc hA).mono hsub
  by_cases hv0 : v = 0
  · simpa [R, hv0] using (le_csSup hB (mem_image_of_mem R h0))
  have hvp := norm_pos_iff.mpr hv0
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hvp.ne']
  have hwK : w ∈ K := by simp [K, Metric.mem_closedBall, hw]
  have hcw : c ≤ ‖A w‖ := by simpa [hw] using hA w
  have hAw : 0 < ‖A w‖ := hc.trans_le hcw
  have hden : ‖A w‖ = ‖v‖⁻¹ * ‖A v‖ := by simp [w, norm_smul]
  have hnum : ‖B w‖ = ‖v‖⁻¹ * ‖B v‖ := by simp [w, Real.norm_eq_abs]
  have hle : ‖B v‖ ≤ R w := by
    change ‖B v‖ ≤ ‖B w‖ / max c ‖A w‖
    rw [max_eq_right hcw, le_div_iff₀ hAw, hden, hnum]
    calc
      ‖B v‖ * (‖v‖⁻¹ * ‖A v‖) = (‖v‖⁻¹ * ‖B v‖) * ‖A v‖ := by ring
      _ ≤ ‖v‖⁻¹ * ‖B v‖ := mul_le_of_le_one_right (by positivity) hv
  exact hle.trans (le_csSup hB (mem_image_of_mem R hwK))
lemma lower [FiniteDimensional ℝ E] (A : E →L[ℝ] F) (hA : Function.Injective A) :
    ∃ c > (0 : ℝ), ∀ v : E, c * ‖v‖ ≤ ‖A v‖ := by
  obtain ⟨K,hK,hK'⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨(K:ℝ)⁻¹, inv_pos.mpr hp, fun v => ?_⟩
  have h := A.bound_of_antilipschitz hK' v
  rw [inv_mul_eq_div, div_le_iff₀ hp]
  simpa [mul_comm] using h
lemma near_lower {X : Type*} [TopologicalSpace X] {A : X → E →L[ℝ] F} {x : X} {s : Set X}
    (hA : ContinuousWithinAt A s x) {c : ℝ} (hc : 0 < c) (hl : ∀ v : E, c * ‖v‖ ≤ ‖A x v‖) :
    ∀ᶠ y in 𝓝[s] x, ∀ v : E, c/2 * ‖v‖ ≤ ‖A y v‖ := by
  have ht : ∀ᶠ y in 𝓝[s] x, ‖A x - A y‖ < c/2 := by
    have h := hA.tendsto (Metric.ball_mem_nhds (A x) (half_pos hc))
    filter_upwards [h] with y hy
    simpa only [mem_preimage, Metric.mem_ball, dist_comm (A y) (A x), dist_eq_norm] using hy
  filter_upwards [ht] with y hy v
  have hh := (A x - A y).le_opNorm v
  change ‖A x v - A y v‖ ≤ ‖A x - A y‖ * ‖v‖ at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg v))
  have htri := norm_add_le (A x v - A y v) (A y v)
  rw [sub_add_cancel] at htri
  linarith [hl v]
lemma continuous_formula [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) :
    Continuous (fun p : (E →L[ℝ] F) × (E →L[ℝ] ℝ) =>
      sSup ((fun v : E => ‖p.2 v‖ / max c ‖p.1 v‖) '' Metric.closedBall 0 1)) := by
  apply (isCompact_closedBall (0 : E) 1).continuous_sSup
  have h1 : Continuous (fun p : ((E →L[ℝ] F) × (E →L[ℝ] ℝ)) × E => ‖p.1.2 p.2‖) :=
    (continuous_snd.comp continuous_fst |>.clm_apply continuous_snd).norm
  have h2 : Continuous (fun p : ((E →L[ℝ] F) × (E →L[ℝ] ℝ)) × E => max c ‖p.1.1 p.2‖) :=
    continuous_const.max ((continuous_fst.comp continuous_fst |>.clm_apply continuous_snd).norm)
  exact h1.div h2 (fun _ => (hc.trans_le (le_max_left _ _)).ne')

lemma nonneg_zero [FiniteDimensional ℝ E] (A : E →L[ℝ] F) (B : E →L[ℝ] ℝ)
    (hi : Function.Injective A) : 0 ≤ sSup (vals A B) ∧ (sSup (vals A B) = 0 ↔ B = 0) := by
  obtain ⟨c,hc,hA⟩ := lower A hi
  have hbd := bdd A B hc hA
  constructor
  · exact le_csSup hbd (zero_mem A B)
  constructor
  · intro h
    ext v
    have hp : 0 < max 1 ‖A v‖ := zero_lt_one.trans_le (le_max_left _ _)
    have hle := le_csSup hbd (scale A B v hp (le_max_right _ _))
    rw [h] at hle
    have hz : ‖B v‖ ≤ 0 := by simpa using (div_le_iff₀ hp).mp hle
    exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  · rintro rfl
    apply le_antisymm (csSup_le ⟨0, zero_mem A 0⟩ ?_) (le_csSup (bdd A 0 hc hA) (zero_mem A 0))
    rintro r ⟨v,hv,rfl⟩
    simp

open OMA.S_mo_109799
set_option maxHeartbeats 600000 in
lemma grad {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X]
    (he : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ (Subtype.val : X → EuclideanSpace ℝ (Fin n)))
    {f : X → ℝ} (hf : ContMDiff (𝓡 d) 𝓘(ℝ,ℝ) ∞ f) :
    Continuous (gradientNorm d f) ∧ (∀ x, 0 ≤ gradientNorm d f x) ∧
      {x | gradientNorm d f x = 0} = {x | mfderiv (𝓡 d) 𝓘(ℝ,ℝ) f x = 0} := by
  have hi := OMAChart.inject_imm he.isImmersion
  have hn (x : X) := nonneg_zero (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin n))
    (mfderiv (𝓡 d) (𝓡 n) Subtype.val x) (mfderiv (𝓡 d) 𝓘(ℝ,ℝ) f x) (hi x)
  refine ⟨?_, fun x => (hn x).1, Set.ext fun x => (hn x).2⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := extChartAt (𝓡 d) x
  let A := fun y : X => fderiv ℝ ((Subtype.val : X → EuclideanSpace ℝ (Fin n)) ∘ ⇑e.symm) (e y)
  let B := fun y : X => fderiv ℝ (f ∘ ⇑e.symm) (e y)
  have hxt : x ∈ e.source := mem_extChartAt_source _
  have ho : IsOpen e.source := isOpen_extChartAt_source x
  have hU : IsOpen e.target := isOpen_extChartAt_target x
  have hA : ContinuousOn A e.source := (OMAChart.chart_diff he.contMDiff x |>.continuousOn_fderiv_of_isOpen hU (by simp)).comp
      (continuousOn_extChartAt x) (fun _ hy => e.map_source hy)
  have hB : ContinuousOn B e.source := (OMAChart.chart_diff hf x |>.continuousOn_fderiv_of_isOpen hU (by simp)).comp
      (continuousOn_extChartAt x) (fun _ hy => e.map_source hy)
  have hchart (y : X) (hy : y ∈ e.source) : gradientNorm d f y = sSup (vals (A y) (B y)) := by
    have h1 := OMAChart.chart_deriv he.contMDiff hy
    have h2 := OMAChart.chart_deriv hf hy
    let D := mfderiv (𝓡 d) (𝓡 d) e y
    change mfderiv (𝓡 d) (𝓡 n) Subtype.val y = (A y).comp D at h1
    change mfderiv (𝓡 d) 𝓘(ℝ,ℝ) f y = (B y).comp D at h2
    unfold gradientNorm
    rw [h1,h2]
    congr 1
    ext r
    constructor
    · rintro ⟨v,hv,hr⟩
      exact ⟨D v,hv,hr⟩
    · rintro ⟨v,hv,hr⟩
      obtain ⟨w, rfl⟩ := (isInvertible_mfderiv_extChartAt hy).surjective v
      exact ⟨w,hv,hr⟩
  have hAi : Function.Injective (A x) := by
    have h1 := OMAChart.chart_deriv he.contMDiff hxt
    let D := mfderiv (𝓡 d) (𝓡 d) e x
    change mfderiv (𝓡 d) (𝓡 n) Subtype.val x = (A x).comp D at h1
    have hd := (isInvertible_mfderiv_extChartAt hxt).surjective
    intro v w h
    obtain ⟨v',rfl⟩ := hd v
    obtain ⟨w',rfl⟩ := hd w
    exact congrArg D (hi x (by rw [h1]; exact h))
  obtain ⟨c,hc,hcA⟩ := lower (A x) hAi
  have hbound := near_lower (hA x hxt) hc hcA
  apply ContinuousWithinAt.continuousAt (s := e.source) _ (ho.mem_nhds hxt)
  have H := (continuous_formula (F := EuclideanSpace ℝ (Fin n)) (E := EuclideanSpace ℝ (Fin d)) (half_pos hc)).continuousAt.comp_continuousWithinAt
    ((hA x hxt).prodMk (hB x hxt))
  apply H.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, hbound] with y hy hb
    exact (hchart y hy).trans (eq_sup (A y) (B y) (half_pos hc) hb)
  · exact (hchart x hxt).trans (eq_sup (A x) (B x) (half_pos hc)
      (fun v => (mul_le_mul_of_nonneg_right (half_le_self hc.le) (norm_nonneg v)).trans (hcA v)))
end OMAGrad

namespace OMADist
lemma leftGlue {m : ℝ → ℝ} {t : ℝ} (h : Tendsto m (𝓝[<] t) (𝓝 (m t))) : ContinuousWithinAt m (Iic t) t := by
  have he : Iic t = Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
  rw [he, continuousWithinAt_union]
  exact ⟨h, continuousWithinAt_singleton⟩
lemma rightGlue {m : ℝ → ℝ} {t : ℝ} (h : Tendsto m (𝓝[>] t) (𝓝 (m t))) : ContinuousWithinAt m (Ici t) t := by
  have he : Ici t = Ioi t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
  rw [he, continuousWithinAt_union]
  exact ⟨h, continuousWithinAt_singleton⟩
set_option maxHeartbeats 600000 in
lemma continuity {X : Type*} [TopologicalSpace X] [CompactSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (hz : volume (f '' {x | g x = 0}) = 0) :
    let m := fun t : ℝ => (volume (f '' {x | g x < t})).toReal
    Monotone m ∧ (∀ t, 0 ≤ m t) ∧ m 0 = 0 ∧ ContinuousWithinAt m (Ici 0) 0 ∧
      (ContinuousOn m (Ici 0) ↔ ∀ t : ℝ, 0 < t →
        volume {p : ℝ | IsLeast (g '' {x : X | f x = p}) t} = 0) := by
  dsimp only
  let A := fun t : ℝ => f '' {x | g x < t}
  let C := fun t : ℝ => f '' {x | g x ≤ t}
  let m := fun t : ℝ => (volume (A t)).toReal
  change Monotone m ∧ (∀ t, 0 ≤ m t) ∧ m 0 = 0 ∧ ContinuousWithinAt m (Ici 0) 0 ∧ _
  have hC t : IsCompact (C t) := (isClosed_le hg continuous_const).isCompact.image hf
  have hfin {s : Set ℝ} (hs : s ⊆ range f) : volume s ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_range hf).measure_lt_top.ne (measure_mono hs)
  have hAfin t : volume (A t) ≠ ⊤ := hfin (image_subset_range _ _)
  have hCfin t : volume (C t) ≠ ⊤ := hfin (image_subset_range _ _)
  have hAm : Monotone A := fun a b h => image_mono fun _ hx => lt_of_lt_of_le hx h
  have unionA (t : ℝ) : (⋃ q : {q : ℚ // (q : ℝ) < t}, C q.1) = A t := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q, x, hx, rfl⟩
      exact ⟨x, lt_of_le_of_lt hx q.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (show g x < t from hx)
      exact ⟨⟨q,hqt⟩, x, hq.le, rfl⟩
  have hAmbl t : MeasurableSet (A t) := by
    rw [← unionA]; exact MeasurableSet.iUnion fun q => (hC q.1).isClosed.measurableSet
  have hm : Monotone m := fun a b h => ENNReal.toReal_mono (hAfin b) (measure_mono (hAm h))
  have hzero : m 0 = 0 := by
    have he : A 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨x, hx, rfl⟩
      exact (not_lt_of_ge (hn x)) hx
    simp [m, he]
  have minExists (p : ℝ) (hp : p ∈ range f) : ∃ x : X, f x = p ∧ ∀ y : X, f y = p → g x ≤ g y := by
    obtain ⟨x,hx⟩ := hp
    exact (isClosed_eq hf continuous_const).isCompact.exists_isMinOn ⟨x,hx⟩ hg.continuousOn
  have interA (t : ℝ) : (⋂ r : ℝ, ⋂ (_ : r > t), A r) = C t := by
    ext p
    simp only [mem_iInter]
    constructor
    · intro hp
      have hpr : p ∈ range f := image_subset_range _ _ (hp (t+1) (by linarith))
      obtain ⟨x,hx,hxmin⟩ := minExists p hpr
      refine ⟨x, ?_, hx⟩
      change g x ≤ t
      by_contra! hh
      obtain ⟨y, hy, hyp⟩ := hp (g x) hh
      exact (not_lt_of_ge (hxmin y hyp)) hy
    · rintro ⟨x,hx,rfl⟩ r hr
      exact ⟨x, lt_of_le_of_lt hx hr, rfl⟩
  have right (t : ℝ) : Tendsto m (𝓝[>] t) (𝓝 ((volume (C t)).toReal)) := by
    have h := tendsto_measure_biInter_gt (μ := volume) (s := A) (a := t)
      (fun r _ => (hAmbl r).nullMeasurableSet) (fun _ _ _ hij => hAm hij) ⟨t+1, by linarith, hAfin _⟩
    rw [interA] at h
    exact (ENNReal.continuousAt_toReal (hCfin t)).tendsto.comp h
  have left (t : ℝ) : ContinuousWithinAt m (Iic t) t := by
    apply leftGlue
    rw [tendsto_order]
    constructor
    · intro a ha
      have hu : (⋃ q : {q : ℚ // (q : ℝ) < t}, A q.1) = A t := by
        ext p
        simp only [mem_iUnion]
        constructor
        · rintro ⟨q,hq⟩; exact hAm q.2.le hq
        · rintro ⟨x,hx,rfl⟩
          obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (show g x < t from hx)
          exact ⟨⟨q,hqt⟩,x,hq,rfl⟩
      have hd : Directed (· ⊆ ·) (fun q : {q : ℚ // (q : ℝ) < t} => A q.1) := by
        intro a b
        rcases le_total (a.1 : ℝ) b.1 with h | h
        · exact ⟨b, hAm h, Subset.rfl⟩
        · exact ⟨a, Subset.rfl, hAm h⟩
      have hex : ∃ y < t, a < m y := by
        by_cases an : a < 0
        · exact ⟨t-1, by linarith, an.trans_le ENNReal.toReal_nonneg⟩
        have ha' : ENNReal.ofReal a < volume (A t) := (ENNReal.ofReal_lt_iff_lt_toReal (not_lt.mp an) (hAfin t)).mpr ha
        rw [← hu, hd.measure_iUnion, lt_iSup_iff] at ha'
        obtain ⟨q,hq⟩ := ha'
        exact ⟨q.1, q.2, (ENNReal.ofReal_lt_iff_lt_toReal (not_lt.mp an) (hAfin _)).mp hq⟩
      obtain ⟨y,hyt,hay⟩ := hex
      have he : Ioi y ∈ 𝓝[<] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hyt)
      filter_upwards [he] with z hz' using hay.trans_le (hm (show y < z from hz').le)
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with z hz' using (hm (show z < t from hz').le).trans_lt hb
  have hC0 : volume (C 0) = 0 := by
    have he : {x | g x ≤ 0} = {x | g x = 0} := by ext x; exact ⟨fun h => le_antisymm h (hn x), fun h => le_of_eq h⟩
    simpa [C, he] using hz
  have h0 : ContinuousWithinAt m (Ici 0) 0 := by
    apply rightGlue
    simpa [hzero, hC0] using right 0
  refine ⟨hm, fun _ => ENNReal.toReal_nonneg, hzero, h0, ?_⟩
  have atom (t : ℝ) : {p : ℝ | IsLeast (g '' {x : X | f x = p}) t} = C t \ A t := by
    ext p
    constructor
    · rintro ⟨⟨x,hx,hgx⟩,hl⟩
      refine ⟨⟨x, hgx.le,hx⟩, ?_⟩
      rintro ⟨y,hy,hyp⟩
      exact (not_lt_of_ge (hl ⟨y,hyp,rfl⟩)) hy
    · rintro ⟨⟨x,hx,hxp⟩,ha⟩
      have hle (y : X) (hy : f y = p) : t ≤ g y := not_lt.mp (fun hh => ha ⟨y,hh,hy⟩)
      refine ⟨⟨x,hxp,le_antisymm hx (hle x hxp)⟩, ?_⟩
      rintro _ ⟨y,hy,he⟩
      exact he ▸ hle y hy
  have atom_iff (t : ℝ) : volume (C t \ A t) = 0 ↔ (volume (C t)).toReal = m t := by
    have hsub : A t ⊆ C t := image_mono fun _ hx => (show _ < t from hx).le
    rw [measure_sdiff hsub (hAmbl t).nullMeasurableSet (hAfin t), tsub_eq_zero_iff_le]
    exact ⟨fun h => congrArg ENNReal.toReal (le_antisymm h (measure_mono hsub)),
      fun h => (ENNReal.toReal_le_toReal (hCfin t) (hAfin t)).mp h.le⟩
  constructor
  · intro hc t ht
    rw [atom, atom_iff]
    have h := (hc t ht.le).mono (show Ioi t ⊆ Ici 0 from fun y hy => ht.le.trans (show t < y from hy).le)
    exact tendsto_nhds_unique (right t) h
  · intro h t ht
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht'
    · exact h0
    · apply ContinuousAt.continuousWithinAt
      rw [continuousAt_iff_continuous_left_right]
      refine ⟨left t, rightGlue ?_⟩
      have ha := h t ht'
      rw [atom, atom_iff] at ha
      simpa [ha] using right t

lemma major {m : ℝ → ℝ} (hm : Monotone m) (hn : ∀ t, 0 ≤ m t) (hz : m 0 = 0)
    (h0 : ContinuousWithinAt m (Ici 0) 0) :
    ∃ B : ℝ → ℝ, ContinuousOn B (Ici 0) ∧ B 0 = 0 ∧ ∀ t, 0 ≤ t → m t ≤ B t := by
  let J : ℝ → ℝ := fun t => ∫ x in (0:ℝ)..t, m x
  have hJ : Continuous J := intervalIntegral.continuous_primitive (fun _ _ => hm.intervalIntegrable) 0
  let B : ℝ → ℝ := fun t => if 0 < t then (J (2*t) - J t)/t else 0
  have B0 : B 0 = 0 := by simp [B]
  have hb (t : ℝ) (ht : 0 ≤ t) : m t ≤ B t ∧ B t ≤ m (2*t) := by
    rcases eq_or_lt_of_le ht with rfl | hp
    · simp [B0, hz]
    have ha : t ≤ 2*t := by linarith
    have he : J (2*t) - J t = ∫ x in t..2*t, m x :=
      intervalIntegral.integral_interval_sub_left hm.intervalIntegrable hm.intervalIntegrable
    have hBt : B t = (J (2*t) - J t)/t := if_pos hp
    rw [hBt, he]
    constructor
    · apply (le_div_iff₀ hp).mpr
      have hh := intervalIntegral.integral_mono_on (μ := volume) ha
        (f := fun _ => m t) intervalIntegrable_const hm.intervalIntegrable (fun x hx => hm hx.1)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, show 2*t-t = t by ring, mul_comm t (m t)] using hh
    · apply (div_le_iff₀ hp).mpr
      have hh := intervalIntegral.integral_mono_on (μ := volume) ha
        (g := fun _ => m (2*t)) hm.intervalIntegrable intervalIntegrable_const (fun x hx => hm hx.2)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, show 2*t-t = t by ring, mul_comm t (m (2*t))] using hh
  refine ⟨B, ?_, B0, fun t ht => (hb t ht).1⟩
  intro t ht
  rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | hp
  · rw [ContinuousWithinAt, B0]
    have htend : Tendsto (fun t : ℝ => 2*t) (𝓝[Ici 0] 0) (𝓝[Ici 0] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have htend0 : Tendsto (fun t : ℝ => 2*t) (𝓝[Ici 0] 0) (𝓝 (2 * (0:ℝ))) :=
          (continuous_const.mul continuous_id : Continuous fun t : ℝ => 2*t).continuousAt.continuousWithinAt
        simpa only [mul_zero] using htend0
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_nonneg (by norm_num) (show 0 ≤ x from hx)
    have htop : Tendsto (fun t => m (2*t)) (𝓝[Ici 0] 0) (𝓝 0) := by
      simpa only [hz, Function.comp_def] using h0.tendsto.comp htend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (hn x).trans (hb x hx).1)
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (hb x hx).2)
  · apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun y : ℝ => (J (2*y)-J y)/y) t := by
      exact ((hJ.comp (continuous_const.mul continuous_id)).sub hJ).continuousAt.div continuous_id.continuousAt hp.ne'
    apply hc.congr
    filter_upwards [Ioi_mem_nhds hp] with y hy
    exact (if_pos (show 0 < y from hy)).symm
end OMADist

theorem OMA.solution : type_of% @OMA.S_mo_109799.main := by
  intro n d X C I hc he f hf
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hc
  obtain ⟨hg, hn, hz⟩ := OMAGrad.grad he hf
  have hz' : volume (f '' {x | OMA.S_mo_109799.gradientNorm d f x = 0}) = 0 := by
    rw [hz]
    exact OMAChart.manifold_sard hf
  obtain ⟨hm, hm', hm0, h0, hcont⟩ := OMADist.continuity hf.continuous hg hn hz'
  exact ⟨h0, hcont, OMADist.major hm hm' hm0 h0⟩