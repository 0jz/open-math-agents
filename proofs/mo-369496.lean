import OMAStatements.S_mo_369496

open Manifold OMA.S_mo_369496 Set Function Filter Bundle Complex Asymptotics Bornology
open scoped BigOperators ContDiff Manifold Matrix Topology Bundle ComplexConjugate

universe u
namespace OMA.Counter369496

abbrev U := UpperHalfPlane.upperHalfPlaneSet
abbrev C := {z : ℂ | 0 ≤ z.im}
noncomputable abbrev J := modelWithCornersSelf ℝ ℂ

theorem no_holo {k : ℂ → ℂ} (hc : ContinuousOn k C) (hd : DifferentiableOn ℂ k U)
    (hbound : ∀ z ∈ C, (k z).im < 1) (hboundary : ∀ z, z.im = 0 → (k z).im = 0)
    (hpos : 0 < (k I).im) : False := by
  let R : Set ℂ := {z | 0 < z.re}
  let q : ℂ → ℂ := fun z => Complex.exp (-I * k (z * I))
  have him (z : ℂ) : (z * I).im = z.re := by simp [Complex.mul_im]
  have hn (z : ℂ) : ‖q z‖ = Real.exp (k (z * I)).im := by simp [q, Complex.norm_exp, Complex.mul_re]
  have hb (z : ℂ) (hz : 0 ≤ z.re) : ‖q z‖ ≤ Real.exp 1 := by
    rw [hn]
    apply Real.exp_le_exp.mpr
    exact (hbound _ (by show 0 ≤ (z * I).im; rwa [him])).le
  have hq : DiffContOnCl ℂ q R := by
    constructor
    · apply DifferentiableOn.cexp
      apply DifferentiableOn.const_mul
      exact hd.comp (differentiable_id.mul_const I).differentiableOn (fun z hz => by simpa [U, him, R] using hz)
    · have hcl : closure R ⊆ {z : ℂ | 0 ≤ z.re} :=
        closure_minimal (fun z hz => show 0 ≤ z.re from le_of_lt (show 0 < z.re from hz)) (isClosed_le continuous_const continuous_re)
      apply ContinuousOn.cexp
      apply ContinuousOn.const_mul
      exact hc.comp (continuous_id.mul continuous_const).continuousOn (fun z hz => by rw [mem_ofPred_eq, him]; exact hcl hz)
  have ho : ∃ c < (2 : ℝ), ∃ B, q =O[cobounded ℂ ⊓ 𝓟 R] fun z => Real.exp (B * ‖z‖ ^ c) := by
    refine ⟨0, by norm_num, 0, IsBigO.of_bound (Real.exp 1) ?_⟩
    refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
    simpa using hb z (le_of_lt hz)
  have hr : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖q x‖ := by
    refine ⟨Real.exp 1, ?_⟩
    change ∀ᶠ x : ℝ in atTop, ‖q x‖ ≤ Real.exp 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact hb x (by simpa using hx)
  have hh (x : ℝ) : ‖q (x * I)‖ ≤ 1 := by
    rw [hn, hboundary, Real.exp_zero]
    simp [him, Complex.mul_re]
  have H := PhragmenLindelof.right_half_plane_of_bounded_on_real hq ho hr hh (z := 1) (by simp)
  rw [hn, one_mul, ← Real.exp_zero] at H
  exact (not_lt_of_ge (Real.exp_le_exp.mp H)) hpos

theorem sign_cr {D : ℂ →L[ℝ] ℂ} (hc : IsConformalMap D) :
    (D I = I * D 1 ∨ D I = -(I * D 1)) ∧ D 1 ≠ 0 := by
  have hL (m : ℂ →L[ℂ] ℂ) : m I = I * m 1 := by
    simpa [smul_eq_mul] using m.map_smul I (1 : ℂ)
  refine ⟨?_, ?_⟩
  · rcases hc.is_complex_or_conj_linear with ⟨m,hm⟩ | ⟨m,hm⟩
    · left
      rw [← hm]
      exact hL m
    · right
      have h1 := congrArg (fun m : ℂ →L[ℝ] ℂ => m 1) hm
      have hI := congrArg (fun m : ℂ →L[ℝ] ℂ => m I) hm
      simp at h1 hI
      have h := hL m
      rwa [hI, h1, neg_eq_iff_eq_neg] at h
  · rcases hc with ⟨c,hc,L,rfl⟩
    have h : L (1 : ℂ) ≠ 0 := fun h => one_ne_zero (L.injective (by simpa using h))
    simp [hc, h]

theorem holo_cases {k : ℂ → ℂ} (hs : ContDiffOn ℝ ∞ k U)
    (hk : ∀ z ∈ U, IsConformalMap (fderiv ℝ k z)) :
    DifferentiableOn ℂ k U ∨ DifferentiableOn ℂ (fun z => -conj (k z)) U := by
  let D := fderiv ℝ k
  have ho := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hd : ContinuousOn D U := by
    have h : ContinuousOn (fderivWithin ℝ k U) U :=
      hs.continuousOn_fderivWithin ho.uniqueDiffOn (by simp)
    apply h.congr
    intro z hz
    exact (fderivWithin_of_isOpen ho hz).symm
  let A : Set ℂ := {z | D z I ≠ -(I * D z 1)}
  let B : Set ℂ := {z | D z I ≠ I * D z 1}
  have hI : ContinuousOn (fun z => D z I) U := hd.clm_apply continuousOn_const
  have h1 : ContinuousOn (fun z => I * D z 1) U := continuousOn_const.mul (hd.clm_apply continuousOn_const)
  have hne : IsOpen ({p : ℂ × ℂ | p.1 = p.2}ᶜ) := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hA : IsOpen (U ∩ A) := (hI.prodMk h1.neg).isOpen_inter_preimage ho hne
  have hB : IsOpen (U ∩ B) := (hI.prodMk h1).isOpen_inter_preimage ho hne
  have hunion : U ⊆ (U ∩ A) ∪ (U ∩ B) := by
    intro z hz
    by_contra h
    have ha : D z I = -(I * D z 1) := by
      by_contra hh
      exact h (Or.inl ⟨hz,hh⟩)
    have hb : D z I = I * D z 1 := by
      by_contra hh
      exact h (Or.inr ⟨hz,hh⟩)
    have he : I * D z 1 = 0 := by linear_combination (ha - hb) / 2
    exact ((sign_cr (hk z hz)).2) ((mul_eq_zero.mp he).resolve_left I_ne_zero)
  have hpre : IsPreconnected U := by
    apply Convex.isPreconnected
    change Convex ℝ {z : ℂ | 0 < z.im}
    exact convex_halfSpace_gt (Complex.imCLM.toLinearMap.isLinear) 0
  have choice' : (∀ z ∈ U, D z I = I * D z 1) ∨ (∀ z ∈ U, D z I = -(I * D z 1)) := by
    by_cases hh : ∀ z ∈ U, D z I = I * D z 1
    · exact Or.inl hh
    right
    push Not at hh
    obtain ⟨b,hb,hnb⟩ := hh
    intro a ha
    by_contra hna
    obtain ⟨w,hw,wa,wb⟩ := hpre _ _ hA hB hunion ⟨a,ha,ha,hna⟩ ⟨b,hb,hb,hnb⟩
    rcases (sign_cr (hk w hw)).1 with e | e
    · exact wb.2 e
    · exact wa.2 e
  rcases choice' with h | h
  · left
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    exact ⟨(hs.differentiableOn (by simp) z hz).differentiableAt (ho.mem_nhds hz), by simpa [D, smul_eq_mul] using h z hz⟩
  · right
    intro z hz
    have hk' := (hs.differentiableOn (by simp) z hz).differentiableAt (ho.mem_nhds hz)
    have H := (conjCLE.hasFDerivAt.comp z hk'.hasFDerivAt).neg
    apply (H.complexOfReal_hasFDerivAt ?_).differentiableAt.differentiableWithinAt
    simp [smul_eq_mul, ← show D z = fderiv ℝ k z from rfl, h z hz]

abbrev HS := EuclideanHalfSpace 2
noncomputable def coord (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
noncomputable def strip : TopologicalSpace.Opens HS :=
  ⟨{p | p.val 0 < 1}, by
    have h : Continuous (fun p : HS => p.val) := continuous_subtype_val
    have h' : Continuous (fun p : HS => p.val 0) := (coord 0).continuous.comp h
    exact isOpen_lt h' continuous_const⟩
abbrev M := ULift.{u} ↥strip

instance : Nonempty M.{u} := ⟨⟨⟨0, by change (0 : Plane) 0 < 1; simp⟩⟩⟩
def stripVal (p : M.{u}) : HS := p.down.val

theorem stripOpen : Topology.IsOpenEmbedding (stripVal : M.{u} → HS) :=
  (IsOpen.isOpenEmbedding_subtypeVal strip.isOpen).comp Homeomorph.ulift.isOpenEmbedding

noncomputable instance : ChartedSpace HS M.{u} := stripOpen.singletonChartedSpace
instance : IsManifold (𝓡∂ 2) ∞ M.{u} := stripOpen.isManifold_singleton
instance : T2Space HS := by
  change T2Space {p : Plane // 0 ≤ p 0}
  infer_instance
instance : SecondCountableTopology HS := by
  change SecondCountableTopology {p : Plane // 0 ≤ p 0}
  infer_instance
instance : SecondCountableTopology M.{u} := Homeomorph.ulift.secondCountableTopology

abbrev N := ↥(surfaceInterior M.{u})
abbrev TN := TangentSpace (𝓡∂ 2) (M := N.{u})
abbrev Diff := Diffeomorph (𝓡∂ 2) J N.{u} UpperHalfPlane ∞
def pointM (p : M.{u}) : Plane := (stripVal p).val
def pointN (p : N.{u}) : Plane := pointM p.val
def height (p : M.{u}) : ℝ := pointM p 0
theorem height_lt (p : M.{u}) : height p < 1 := p.down.property
@[simp] theorem chartM (x y : M.{u}) : extChartAt (𝓡∂ 2) x y = pointM y := by rfl
@[simp] theorem chartN (x y : N.{u}) : extChartAt (𝓡∂ 2) x y = pointN y := by rfl

theorem boundary_strip (p : M.{u}) : p ∈ (𝓡∂ 2).boundary M ↔ height p = 0 := by
  change extChartAt (𝓡∂ 2) p p ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [chartM, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

theorem interior_strip (p : M.{u}) : p ∈ (𝓡∂ 2).interior M ↔ 0 < height p := by
  change extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [chartM, interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

theorem chartN_source (x : N.{u}) : (extChartAt (𝓡∂ 2) x).source = univ := by
  rw [extChartAt_source]
  unfold chartAt
  simp [ChartedSpace.chartAt]

theorem smooth_height : ContMDiff (𝓡∂ 2) (modelWithCornersSelf ℝ ℝ) ∞ (height : M.{u} → ℝ) := by
  intro x
  have h : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (extChartAt (𝓡∂ 2) x) x := contMDiffAt_extChartAt
  have hm : (fun p : M.{u} => extChartAt (𝓡∂ 2) x p) = pointM := funext (chartM x)
  exact (coord 0).contDiff.contMDiff.contMDiffAt.comp x (hm ▸ h)

theorem strip_top : SimplyConnectedSpace M.{u} := by
  let A : Set Plane := {p | 0 ≤ p 0 ∧ p 0 < 1}
  let f : M.{u} → A := fun x => ⟨pointM x,(stripVal x).property,height_lt x⟩
  have h : Topology.IsEmbedding (pointM : M.{u} → Plane) :=
    Topology.IsEmbedding.subtypeVal.comp stripOpen.isEmbedding
  have hf : Topology.IsEmbedding f := h.codRestrict A _
  have hsur : Surjective f := by
    rintro ⟨p,h0,h1⟩
    exact ⟨⟨⟨⟨p,h0⟩,by exact h1⟩⟩,rfl⟩
  have hc' : Convex ℝ {p : Plane | p 0 < 1} := convex_halfSpace_lt (coord 0).toLinearMap.isLinear 1
  have hc : Convex ℝ A := EuclideanHalfSpace.convex.inter hc'
  letI := hc.contractibleSpace ⟨0,by simp [A]⟩
  exact (hf.toHomeomorphOfSurjective hsur).toHomotopyEquiv.simplyConnectedSpace

theorem bd_conn : IsConnected ((𝓡∂ 2).boundary M.{u}) := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have he : e 0 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  have he' : e 1 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  let f : ℝ → ↥strip := fun r => ⟨⟨r • e, by change 0 ≤ r * e 0; simp [he]⟩, by change r * e 0 < 1; simp [he]⟩
  have hf : Continuous f := (continuous_id.smul continuous_const).subtype_mk _ |>.subtype_mk _
  let g : ℝ → M.{u} := fun r => ⟨f r⟩
  have hg : Continuous g := Homeomorph.ulift.symm.continuous.comp hf
  have H : range g = (𝓡∂ 2).boundary M.{u} := by
    ext x
    rw [boundary_strip]
    constructor
    · rintro ⟨r,rfl⟩
      change r * e 0 = 0
      simp [he]
    · intro hx
      refine ⟨pointM x 1, ULift.ext _ _ (Subtype.ext (EuclideanHalfSpace.ext _ _ ?_))⟩
      ext i
      fin_cases i
      · change _ * e 0 = height x; simp [he,hx]
      · change pointM x 1 * e 1 = pointM x 1; simp [he']
  rw [← H]
  exact isConnected_range hg

def S : Set Plane := {p : Plane | 0 < p 0 ∧ p 0 < 1}

theorem openS : IsOpen S :=
  (isOpen_lt continuous_const (coord 0).continuous).inter
    (isOpen_lt (coord 0).continuous continuous_const)

theorem chartN_target (x : N.{u}) : (extChartAt (𝓡∂ 2) x).target = S := by
  ext p
  constructor
  · intro hp
    let y := (extChartAt (𝓡∂ 2) x).symm p
    have he : pointN y = p := by rw [← chartN x y]; exact (extChartAt (𝓡∂ 2) x).right_inv hp
    rw [← he]
    exact ⟨(interior_strip y.val).1 y.property, height_lt y.val⟩
  · rintro ⟨h0,h1⟩
    let y : M.{u} := ⟨⟨⟨p,h0.le⟩,by exact h1⟩⟩
    let z : N.{u} := ⟨y,(interior_strip y).2 h0⟩
    have hz := (extChartAt (𝓡∂ 2) x).map_source (by rw [chartN_source]; trivial : z ∈ _)
    rw [chartN] at hz
    exact hz

theorem xS (x : N.{u}) : pointN x ∈ S := ⟨(interior_strip x.val).1 x.property,height_lt x.val⟩

theorem local_coords (x y : N.{u}) (p : Plane) (hp : p ∈ S) :
    (extChartAt (𝓡∂ 2) y ∘ (extChartAt (𝓡∂ 2) x).symm) =ᶠ[𝓝 p] id := by
  filter_upwards [openS.mem_nhds hp] with w hw
  rw [← chartN_target x] at hw
  simpa only [Function.comp_apply, chartN, id_eq] using (extChartAt (𝓡∂ 2) x).right_inv hw

theorem deriv_invN (x : N.{u}) (y : Plane) (hy : y ∈ S) :
    mfderiv (𝓡 2) (𝓡∂ 2) (extChartAt (𝓡∂ 2) x).symm y = ContinuousLinearMap.id ℝ Plane := by
  have hy' : y ∈ (extChartAt (𝓡∂ 2) x).target := by rwa [chartN_target]
  apply HasMFDerivAt.mfderiv
  refine ⟨(mdifferentiableOn_extChartAt_symm (I := 𝓡∂ 2) _ hy').continuousWithinAt.continuousAt ?_, ?_⟩
  · rw [chartN_target]; exact openS.mem_nhds hy
  · change HasFDerivWithinAt (extChartAt (𝓡∂ 2) ((extChartAt (𝓡∂ 2) x).symm y) ∘ (extChartAt (𝓡∂ 2) x).symm) _ _ y
    exact ((hasFDerivAt_id y).congr_of_eventuallyEq (local_coords _ _ _ hy)).hasFDerivWithinAt

theorem ccore (x y b : N.{u}) : (tangentBundleCore (𝓡∂ 2) N.{u}).coordChange (achart HS x) (achart HS y) b = ContinuousLinearMap.id ℝ Plane := by
  rw [tangentBundleCore_coordChange]
  change fderivWithin ℝ (extChartAt (𝓡∂ 2) y ∘ (extChartAt (𝓡∂ 2) x).symm) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) x b) = _
  have hp : extChartAt (𝓡∂ 2) x b ∈ S := by rw [chartN]; exact xS b
  exact ((hasFDerivAt_id _).congr_of_eventuallyEq (local_coords x y _ hp)).hasFDerivWithinAt.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self _))

theorem base_N (x y : N.{u}) : y ∈ (trivializationAt Plane TN x).baseSet := by
  change y ∈ (chartAt HS x).source
  rw [← extChartAt_source (𝓡∂ 2), chartN_source]
  trivial

theorem symmL_N (x y : N.{u}) : (trivializationAt Plane TN x).symmL ℝ y = ContinuousLinearMap.id ℝ Plane := by
  have h : y ∈ (chartAt HS x).source := base_N x y
  rw [TangentBundle.symmL_trivializationAt_eq_core h, ccore]

noncomputable def flat (b : N.{u}) : TN b →L[ℝ] TN b →L[ℝ] ℝ := innerSL ℝ (E := Plane)

theorem he_flat (x y : N.{u}) : ((trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (fun b : N.{u} => TN b →L[ℝ] TN b →L[ℝ] ℝ) x) ⟨y, flat y⟩).2 = innerSL ℝ (E := Plane) := by
  ext1 v
  ext1 w
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates Plane TN (Plane →L[ℝ] ℝ) (fun b : N.{u} => TN b →L[ℝ] ℝ) x y x y (flat y) v w = _
  rw [inCoordinates_apply_eq₂ (base_N x y) (base_N x y) (by simp)]
  rw [← (trivializationAt Plane TN x).symmL_apply (R := ℝ) (base_N x y) v,
      ← (trivializationAt Plane TN x).symmL_apply (R := ℝ) (base_N x y) w, symmL_N]
  change (Bundle.Trivial.trivialization N.{u} ℝ).linearMapAt ℝ y (flat y v w) = _
  rw [Bundle.Trivial.linearMapAt_trivialization]
  rfl

noncomputable def metric : SurfaceMetric M.{u} where
  inner := flat
  symm _ v w := by
    let v' : Plane := v
    let w' : Plane := w
    exact real_inner_comm w' v'
  pos _ v h := by
    let v' : Plane := v
    exact real_inner_self_pos.2 (show v' ≠ 0 from h)
  isVonNBounded _ := (riemannianMetricVectorSpace Plane).isVonNBounded 0
  contMDiff := by
    intro x
    apply (contMDiffAt_section (s := flat) x).2
    apply contMDiffAt_const.congr_of_eventuallyEq
    exact Eventually.of_forall (he_flat x)

theorem harmonic_height (x : N.{u}) : laplaceBeltramiAt metric height x = 0 := by
  classical
  let c := extChartAt (𝓡∂ 2) x
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let V : Plane → ℝ := fun y => height (c.symm y).val
  let G : Plane → Matrix (Fin 2) (Fin 2) ℝ := fun y => Matrix.of fun i j =>
    metric.toRiemannianMetric.inner (c.symm y)
      (mfderiv (𝓡 2) (𝓡∂ 2) c.symm y (e i)) (mfderiv (𝓡 2) (𝓡∂ 2) c.symm y (e j))
  let ρ := fun y => Real.sqrt (G y).det
  let flux := fun i y => ρ y * (∑ j : Fin 2, ((G y)⁻¹) i j * fderiv ℝ V y (e j))
  change (∑ i : Fin 2, fderiv ℝ (flux i) (c x) (e i)) / ρ (c x) = 0
  have hV (y : Plane) (hy : y ∈ S) : fderiv ℝ V y = coord 0 := by
    apply HasFDerivAt.fderiv
    apply (coord 0).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [openS.mem_nhds hy] with w hw
    have hw' : w ∈ c.target := by change w ∈ (extChartAt (𝓡∂ 2) x).target; rwa [chartN_target]
    have H := congrArg (fun v : Plane => v 0) (c.right_inv hw')
    change extChartAt (𝓡∂ 2) x (c.symm w) 0 = w 0 at H
    rw [chartN] at H
    exact H
  have hG (y : Plane) (hy : y ∈ S) : G y = 1 := by
    ext i j
    change flat (c.symm y) (mfderiv (𝓡 2) (𝓡∂ 2) c.symm y (e i)) (mfderiv (𝓡 2) (𝓡∂ 2) c.symm y (e j)) = _
    rw [show mfderiv (𝓡 2) (𝓡∂ 2) c.symm y = _ from deriv_invN x y hy]
    change inner ℝ (e i) (e j) = _
    rw [OrthonormalBasis.inner_eq_ite]
    simp [Matrix.one_apply]
  have hf (i : Fin 2) : fderiv ℝ (flux i) (c x) = 0 := by
    apply HasFDerivAt.fderiv
    let r : ℝ := ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * coord 0 (e j)
    apply (hasFDerivAt_const r (c x)).congr_of_eventuallyEq
    have hx : c x ∈ S := by change extChartAt (𝓡∂ 2) x x ∈ S; rw [chartN]; exact xS x
    filter_upwards [openS.mem_nhds hx] with y hy
    simp [flux, ρ, r, hG y hy, hV y hy]
  simp [hf]

noncomputable def readC : Plane →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp ((coord 1).prod (coord 0))
@[simp] theorem readC_im (v : Plane) : (readC v).im = v 0 := by rfl
@[simp] theorem readC_re (v : Plane) : (readC v).re = v 1 := by rfl

theorem inner_coords (x y : ℂ) : inner ℝ x y = x.re * y.re + x.im * y.im := by
  change (y * conj x).re = _
  simp [Complex.mul_re, mul_comm]

theorem readC_inner (v w : Plane) : inner ℝ (readC v) (readC w) = inner ℝ v w := by
  rw [inner_coords, PiLp.inner_apply, Fin.sum_univ_two]
  simp [add_comm, mul_comm]

theorem chartH (x y : UpperHalfPlane) : extChartAt J x y = (y : ℂ) := by rfl

theorem chartH_t (x : UpperHalfPlane) : (extChartAt J x).target = U := by
  simp [chartAt, ChartedSpace.chartAt, UpperHalfPlane.range_coe, J]

instance : IsManifold J ∞ UpperHalfPlane := UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton

theorem derivH (x : UpperHalfPlane) : mfderiv J J (fun y : UpperHalfPlane => (y : ℂ)) x = ContinuousLinearMap.id ℝ ℂ := by
  apply HasMFDerivAt.mfderiv
  refine ⟨UpperHalfPlane.continuous_coe.continuousAt,?_⟩
  change HasFDerivWithinAt (fun w => (((extChartAt J x).symm w : UpperHalfPlane) : ℂ)) _ _ _
  apply HasFDerivAt.hasFDerivWithinAt
  apply (hasFDerivAt_id _).congr_of_eventuallyEq
  have hx : extChartAt J x x ∈ U := x.coe_im_pos
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hx] with w hw
  have hw' : w ∈ (extChartAt J x).target := by rw [chartH_t]; exact hw
  exact (extChartAt J x).right_inv hw'

theorem inv_maps (f : Diff.{u}) (y : UpperHalfPlane) :
    let D : Plane →L[ℝ] ℂ := mfderiv (𝓡∂ 2) J (fun x => (f x : ℂ)) (f.symm y)
    let E : ℂ →L[ℝ] Plane := mfderiv J (𝓡∂ 2) f.symm y
    ∀ v : ℂ, D (E v) = v := by
  dsimp only
  have hf := f.contMDiff.mdifferentiable (by simp)
  have hg := f.symm.contMDiff.mdifferentiable (by simp)
  have h : mfderiv J J (fun z : UpperHalfPlane => (f (f.symm z) : ℂ)) y = ContinuousLinearMap.id ℝ ℂ := by
    have eq : (fun z : UpperHalfPlane => (f (f.symm z) : ℂ)) = (fun z : UpperHalfPlane => (z : ℂ)) := by
      funext z
      rw [f.apply_symm_apply]
    rw [mfderiv_congr eq]
    exact derivH y
  have hd : MDifferentiable (𝓡∂ 2) J (fun x => (f x : ℂ)) := by
    apply MDifferentiable.comp _ hf
    intro z
    apply mdifferentiableAt_extChartAt (I := J) (x := z)
    exact mem_chart_source _ _
  have h' := mfderiv_comp y (hd (f.symm y)) (hg y)
  change mfderiv J J (fun z : UpperHalfPlane => (f (f.symm z) : ℂ)) y = _ at h'
  rw [h] at h'
  intro v
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h').symm

theorem inv_conformal (f : Diff.{u}) (y : UpperHalfPlane)
    (hf : ∀ x : N.{u}, IsConformalMap (show Plane →L[ℝ] ℂ from mfderiv (𝓡∂ 2) J (fun p => (f p : ℂ)) x)) :
    IsConformalMap (readC.comp (show ℂ →L[ℝ] Plane from mfderiv J (𝓡∂ 2) f.symm y)) := by
  let D : Plane →L[ℝ] ℂ := mfderiv (𝓡∂ 2) J (fun p => (f p : ℂ)) (f.symm y)
  let E : ℂ →L[ℝ] Plane := mfderiv J (𝓡∂ 2) f.symm y
  have hDE (z : ℂ) : D (E z) = z := inv_maps f y z
  obtain ⟨a,ha,hD⟩ := (isConformalMap_iff D).mp (hf (f.symm y))
  change IsConformalMap (readC.comp E)
  refine (isConformalMap_iff _).mpr ⟨a⁻¹, inv_pos.mpr ha, fun v w => ?_⟩
  change inner ℝ (readC (E v)) (readC (E w)) = a⁻¹ * inner ℝ v w
  have heq := hD (E v) (E w)
  rw [hDE v, hDE w] at heq
  rw [readC_inner, heq, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem coord_inverse (f : Diff.{u}) (k : ℂ → ℂ)
    (hk : ∀ z (hz : 0 < z.im), k z = readC (pointN (f.symm ⟨z,hz⟩)))
    (hf : ∀ x : N.{u}, IsConformalMap (show Plane →L[ℝ] ℂ from mfderiv (𝓡∂ 2) J (fun p => (f p : ℂ)) x)) :
    ContDiffOn ℝ ∞ k U ∧ ∀ z ∈ U, IsConformalMap (fderiv ℝ k z) := by
  have hh (z : ℂ) (hz : z ∈ U) : ContDiffAt ℝ ∞ k z ∧ IsConformalMap (fderiv ℝ k z) := by
    let y : UpperHalfPlane := ⟨z,hz⟩
    let Z := writtenInExtChartAt J (𝓡∂ 2) y f.symm
    have hR : range J = (univ : Set ℂ) := ModelWithCorners.range_eq_univ _
    have hc : ContDiffAt ℝ ∞ Z z := by
      have H := (contMDiffAt_iff.mp (f.symm.contMDiff y)).2
      change ContDiffWithinAt ℝ ∞ Z (range J) z at H
      rwa [hR, contDiffWithinAt_univ] at H
    have hd : HasFDerivAt Z (show ℂ →L[ℝ] Plane from mfderiv J (𝓡∂ 2) f.symm y) z := by
      have H := ((f.symm.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt).2
      change HasFDerivWithinAt Z (show ℂ →L[ℝ] Plane from mfderiv J (𝓡∂ 2) f.symm y) (range J) z at H
      rwa [hR, hasFDerivWithinAt_univ] at H
    have eq : k =ᶠ[𝓝 z] readC ∘ Z := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      have hw' : w ∈ (extChartAt J y).target := by rw [chartH_t]; exact hw
      have he : (extChartAt J y).symm w = (⟨w,hw⟩ : UpperHalfPlane) :=
        UpperHalfPlane.ext ((extChartAt J y).right_inv hw')
      simpa only [Z, writtenInExtChartAt, Function.comp_apply, he, chartN] using hk w hw
    refine ⟨(readC.contDiff.contDiffAt.comp z hc).congr_of_eventuallyEq eq, ?_⟩
    rw [((readC.hasFDerivAt.comp z hd).congr_of_eventuallyEq eq).fderiv]
    exact inv_conformal f y hf
  exact ⟨fun z hz => (hh z hz).1.contDiffWithinAt, fun z hz => (hh z hz).2⟩

theorem inverse_extension (f : Diff.{u}) (F : M.{u} ≃ₜ ClosedUpperHalfPlane)
    (hF : ∀ x : N.{u}, (F x.val).val = (f x : ℂ)) :
    ∃ k : ℂ → ℂ, ContinuousOn k C ∧ (∀ z ∈ C, (k z).im < 1) ∧
      (∀ z, z.im = 0 → (k z).im = 0) ∧ (0 < (k I).im) ∧
      (∀ z (hz : 0 < z.im), k z = readC (pointN (f.symm ⟨z,hz⟩))) := by
  let fbar : ClosedUpperHalfPlane → ℂ := fun z => readC (pointM (F.symm z))
  let k : ℂ → ℂ := fun z => if h : 0 ≤ z.im then fbar ⟨z,h⟩ else 0
  have he (z : ClosedUpperHalfPlane) : k z.val = fbar z := by simp [k,z.property]
  have hs (z : UpperHalfPlane) : F.symm ⟨(z : ℂ),z.coe_im_pos.le⟩ = (f.symm z).val := by
    apply F.injective
    rw [F.apply_symm_apply]
    apply Subtype.ext
    simpa using (hF (f.symm z)).symm
  refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : ClosedUpperHalfPlane => k z.val)
    simp only [he]
    have h : Continuous (pointM : M.{u} → Plane) := continuous_subtype_val.comp stripOpen.continuous
    exact readC.continuous.comp (h.comp F.symm.continuous)
  · intro z hz
    rw [he (⟨z,hz⟩ : ClosedUpperHalfPlane)]
    exact height_lt (F.symm ⟨z,hz⟩)
  · intro z hz
    let w : ClosedUpperHalfPlane := ⟨z,hz.ge⟩
    let p := F.symm w
    rw [he w]
    change height p = 0
    have hn : 0 ≤ height p := (stripVal p).property
    by_contra h
    have hp : 0 < height p := lt_of_le_of_ne hn (Ne.symm h)
    let x : N.{u} := ⟨p,(interior_strip p).2 hp⟩
    have e : (F x.val).val = z := congrArg Subtype.val (F.apply_symm_apply w)
    rw [hF x] at e
    exact (f x).coe_im_pos.ne' (by rw [e,hz])
  · let y := UpperHalfPlane.I
    let w : ClosedUpperHalfPlane := ⟨(y : ℂ), y.coe_im_pos.le⟩
    have h' : k I = fbar w := he w
    rw [h']
    change 0 < height (F.symm w)
    have hh : F.symm w = (f.symm y).val := hs y
    rw [hh]
    exact (interior_strip _).1 (f.symm y).property
  · intro z hz
    rw [he (⟨z,hz.le⟩ : ClosedUpperHalfPlane)]
    change readC (pointM (F.symm ⟨z,hz.le⟩)) = _
    rw [hs (⟨z,hz⟩ : UpperHalfPlane)]
    rfl

end OMA.Counter369496

open OMA.Counter369496 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369496.main) := by
  intro h
  letI : SimplyConnectedSpace M := strip_top
  obtain ⟨f,hf,F,hF⟩ := h M bd_conn.nonempty bd_conn metric height smooth_height harmonic_height
    (fun x => (interior_strip x.val).1 x.property) (fun x hx => (boundary_strip x).1 hx)
  have hconf (x : N) : IsConformalMap (show Plane →L[ℝ] ℂ from mfderiv (𝓡∂ 2) J (fun p => (f p : ℂ)) x) := by
    let D : Plane →L[ℝ] ℂ := mfderiv (𝓡∂ 2) J (fun p => (f p : ℂ)) x
    obtain ⟨a,ha,hh⟩ := hf x
    apply (isConformalMap_iff D).2
    refine ⟨a,ha,fun v w => ?_⟩
    rw [inner_coords]
    exact hh v w
  obtain ⟨k,hc,hb,hbd,hpos,hk⟩ := inverse_extension f F hF
  obtain ⟨hs,hks⟩ := coord_inverse f k hk hconf
  rcases holo_cases hs hks with hd | hd
  · exact no_holo hc hd hb hbd hpos
  · have hcont : ContinuousOn (fun z => -conj (k z)) C := (Complex.continuous_conj.comp_continuousOn hc).neg
    apply no_holo hcont hd
    · intro z hz; simpa using hb z hz
    · intro z hz; simpa using hbd z hz
    · simpa using hpos