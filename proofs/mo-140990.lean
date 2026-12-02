import OMAStatements.S_mo_140990

namespace OMA
open S_mo_140990 MeasureTheory InnerProductSpace
open scoped ComplexInnerProductSpace

lemma closed_core_criterion {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    (∃ N : Subgroup G, N ≤ H ∧ N.Normal ∧ IsCocompact N) ↔
      CompactSpace (G ⧸ H.normalCore) := by
  constructor
  · rintro ⟨N, hNH, hn, _, hNc⟩
    letI := hn
    letI := hNc
    have hle : N ≤ H.normalCore := Subgroup.normal_le_normalCore.mpr hNH
    let f := QuotientGroup.map N H.normalCore (MonoidHom.id G) hle
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨QuotientGroup.mk x, rfl⟩
    have hfc : Continuous f := by
      apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.2
      exact QuotientGroup.continuous_mk
    exact hf.compactSpace hfc
  · intro hc
    refine ⟨H.normalCore, Subgroup.normalCore_le H, inferInstance, ?_, hc⟩
    have heq : (H.normalCore : Set G) = ⋂ a : G, (fun x : G => a * x * a⁻¹) ⁻¹' (H : Set G) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
      rfl
    rw [heq]
    exact isClosed_iInter fun a => hH.preimage ((continuous_const.mul continuous_id).mul continuous_const)

lemma cover_of_compact {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group K] (N : Subgroup G) [N.Normal] [CompactSpace (G ⧸ N)]
    (r : G ⧸ N →* K) (U : Set G) (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ F : Set G, F.Finite ∧ ∀ g : G, ∃ a ∈ F, ∃ u ∈ U,
      r (QuotientGroup.mk g) = r (QuotientGroup.mk (a * u)) := by
  classical
  let q : G → G ⧸ N := QuotientGroup.mk
  let V : G → Set (G ⧸ N) := fun a => q '' ((fun x : G => a * x) '' U)
  have ho : ∀ a, IsOpen (V a) := fun a =>
    QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft a).isOpenMap _ hU)
  have hcov : Set.univ ⊆ ⋃ a, V a := by
    intro x _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact Set.mem_iUnion.mpr ⟨g, g, ⟨1, h1, mul_one _⟩, rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V ho hcov
  refine ⟨F, F.finite_toSet, fun g => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hF (Set.mem_univ (q g)))
  obtain ⟨haF, y, ⟨u, hu, rfl⟩, he⟩ := Set.mem_iUnion.mp ha
  exact ⟨a, haF, u, hu, congrArg r he.symm⟩

lemma compact_of_cover {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [Group K] (r : G →* K)
    (h : ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∃ F : Set G, F.Finite ∧ ∀ g : G, ∃ a ∈ F, ∃ u ∈ U, r g = r (a * u)) :
    CompactSpace (G ⧸ r.ker) := by
  obtain ⟨C, hC, hc⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨U, hUC, hU, h1⟩ := mem_nhds_iff.mp hc
  obtain ⟨F, hF, hf⟩ := h U hU h1
  let q : G → G ⧸ r.ker := QuotientGroup.mk
  let V : G → Set (G ⧸ r.ker) := fun a => (fun u => q (a * u)) '' C
  have hv : ∀ a, IsCompact (V a) := fun a => hC.image (QuotientGroup.continuous_mk.comp (continuous_const_mul a))
  refine ⟨(hF.isCompact_biUnion fun a _ => hv a).of_isClosed_subset isClosed_univ ?_⟩
  intro x _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, ha, u, hu, he⟩ := hf g
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, u, hUC hu, ?_⟩⟩
  apply (QuotientGroup.quotientKerEquivRange r).injective
  exact Subtype.ext he.symm

lemma covariance_operator {G E : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (μ : Measure G) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (w : G → E) (hw : Continuous w) {g : G} (hng : w g ≠ 0) :
    ∃ T : E →L[ℂ] E, IsCompactOperator T ∧ (T : E →ₗ[ℂ] E).IsSymmetric ∧ T ≠ 0 ∧
      ∀ x, T x = ∫ t, ⟪w t, x⟫ • w t ∂μ := by
  let A : G → (E →L[ℂ] E) := fun t => rankOne ℂ (w t) (w t)
  have hA : Continuous A := by
    change Continuous (fun t => (ContinuousLinearMap.smulRightL ℂ E E) (innerSL ℂ (w t)) (w t))
    exact ((ContinuousLinearMap.smulRightL ℂ E E).continuous.comp ((innerSL ℂ).continuous.comp hw)).clm_apply hw
  have hi := hA.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  let T := ∫ t, A t ∂μ
  have hTx (x : E) : T x = ∫ t, ⟪w t, x⟫ • w t ∂μ := ContinuousLinearMap.integral_apply hi x
  refine ⟨T, ?_, ?_, ?_, hTx⟩
  · let K := (compactOperator (RingHom.id ℂ) E E).restrictScalars ℝ
    have hk : IsClosed (K : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
    have hm (t : G) : A t ∈ K := by
      change IsCompactOperator (rankOne ℂ (w t) (w t))
      rw [rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.toSpanSingleton ℂ (w t))).comp_clm _
    letI : CompleteSpace K := hk.completeSpace_coe
    let B : G → K := fun t => ⟨A t, hm t⟩
    have hb : Continuous B := hA.subtype_mk _
    have hbi := hb.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have h := K.subtypeL.integral_comp_comm hbi
    change T = ((∫ t, B t ∂μ : K) : E →L[ℂ] E) at h
    change T ∈ K
    rw [h]
    exact Subtype.property _
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    change star T = T
    rw [ContinuousLinearMap.star_eq_adjoint]
    let f := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap
    have hσ (r : ℝ) (x : ℂ) : (starRingEnd ℂ) (r • x) = r • (starRingEnd ℂ) x := by
      simp [Algebra.smul_def]
    have hi' := ContinuousLinearMap.integral_comp_commSL hσ f hi
    change (∫ t, f (A t) ∂μ) = f T at hi'
    change f T = T
    rw [← hi']
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => adjoint_rankOne _ _)
  · let l : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (w g)).restrictScalars ℝ)
    have hs : (fun t => l (⟪w t, w g⟫ • w t)) = fun t => ‖⟪w t, w g⟫‖ ^ 2 := by
      funext t
      change (⟪w g, ⟪w t, w g⟫ • w t⟫).re = _
      rw [inner_smul_right]
      change RCLike.re (⟪w t, w g⟫ * ⟪w g, w t⟫) = _
      rw [inner_mul_symm_re_eq_norm, norm_mul, pow_two, ← norm_inner_symm (𝕜 := ℂ) (w t) (w g)]
    have hc : Continuous (fun t => ‖⟪w t, w g⟫‖ ^ 2) := (hw.inner continuous_const).norm.pow _
    have hp := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ)
      (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (x := g) (by simp [hng])
    intro hT
    have hci : Continuous (fun t => ⟪w t, w g⟫ • w t) := (hw.inner continuous_const).smul hw
    have hh := l.integral_comp_comm (hci.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
    change (∫ t, l (⟪w t, w g⟫ • w t) ∂μ) = l (∫ t, ⟪w t, w g⟫ • w t ∂μ) at hh
    rw [hs, ← hTx, hT] at hh
    simp at hh
    exact (ne_of_gt hp) hh

lemma unitary_of_isometries {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (U : G → E →ₗᵢ[ℂ] E) (h1 : ∀ x, U 1 x = x)
    (hm : ∀ g h x, U (g * h) x = U g (U h x))
    (hc : ∀ x, Continuous (fun g => U g x)) {z : G} {v : E} (hv : U z v ≠ v) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : G →* Matrix.unitaryGroup (Fin n) ℂ, Continuous r ∧ r z ≠ 1 := by
  classical
  let n := Module.finrank ℂ E
  let b := stdOrthonormalBasis ℂ E
  let A := LinearMap.toMatrixAlgEquiv b.toBasis
  let M : G →* Matrix (Fin n) (Fin n) ℂ := {
    toFun := fun g => A (U g).toLinearMap
    map_one' := by
      have h : (U 1).toLinearMap = 1 := LinearMap.ext h1
      rw [h, map_one]
    map_mul' := fun g h => by
      have he : (U (g * h)).toLinearMap = (U g).toLinearMap * (U h).toLinearMap := LinearMap.ext (hm g h)
      simp only [he, map_mul] }
  have hent (g : G) (i j : Fin n) : M g i j = ⟪b i, U g (b j)⟫ := by
    change LinearMap.toMatrix b.toBasis b.toBasis (U g).toLinearMap i j = _
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    rfl
  have hunit (g : G) : M g ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    have hs : star (M g) = M g⁻¹ := by
      ext i j
      rw [Matrix.star_apply, hent, hent, ← starRingEnd_apply, inner_conj_symm]
      have e := (U g).inner_map_map (b i) (U g⁻¹ (b j))
      rw [← hm, mul_inv_cancel, h1] at e
      exact e
    rw [Matrix.mem_unitaryGroup_iff', hs, ← map_mul, inv_mul_cancel, map_one]
  let r : G →* Matrix.unitaryGroup (Fin n) ℂ := {
    toFun := fun g => ⟨M g, hunit g⟩
    map_one' := Subtype.ext M.map_one
    map_mul' := fun g h => Subtype.ext (M.map_mul g h) }
  refine ⟨n, Module.finrank_pos, r, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact continuous_matrix fun i j => by simpa only [hent] using continuous_const.inner (hc (b j))
  · intro h
    have he : M z = M 1 := (congrArg Subtype.val h).trans M.map_one.symm
    have he' := LinearMap.congr_fun (A.injective he) v
    exact hv (he'.trans (h1 v))

lemma finite_rep_from_orbit {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : G → E →ₗᵢ[ℂ] E) (h1 : ∀ x, U 1 x = x)
    (hm : ∀ g h x, U (g * h) x = U g (U h x))
    {z : G} {v : E} (hv : U z v ≠ v) (hc : Continuous (fun g => U g v)) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : G →* Matrix.unitaryGroup (Fin n) ℂ, Continuous r ∧ ∃ g, r g ≠ 1 := by
  classical
  let w (t : G) := U t (U z v - v)
  have hw : Continuous w := by
    simp only [w, map_sub, ← hm]
    exact (hc.comp (continuous_mul_const z)).sub hc
  have hwn : w 1 ≠ 0 := by simpa only [w, h1, sub_ne_zero] using hv
  obtain ⟨T, ht, hs, hnt, heval⟩ := covariance_operator Measure.haar w hw hwn
  have huw (g t : G) : U g (w t) = w (g * t) := (hm g t _).symm
  have hin (g : G) (x y : E) : ⟪U g x, y⟫ = ⟪x, U g⁻¹ y⟫ := by
    have hh := (U g).inner_map_map x (U g⁻¹ y)
    rwa [← hm, mul_inv_cancel, h1] at hh
  have hcomm (g : G) (x : E) : U g (T x) = T (U g x) := by
    rw [heval x, ← (U g).integral_comp_comm, heval (U g x)]
    calc
      (∫ t, U g (⟪w t, x⟫ • w t) ∂Measure.haar) =
          ∫ t, ⟪w (g * t), U g x⟫ • w (g * t) ∂Measure.haar := by
        apply integral_congr_ae
        filter_upwards with t
        rw [map_smul, ← huw, (U g).inner_map_map]
      _ = _ := by
        exact (measurePreserving_mul_left Measure.haar g).integral_comp
          (Homeomorph.mulLeft g).measurableEmbedding (fun t : G => ⟪w t, U g x⟫ • w t)
  have h0 : ∃ c : ℂ, c ≠ 0 ∧ Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) c := by
    by_contra! hh
    exact hnt ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero ht hs).mp (fun c h => by by_contra hn; exact hh c hn h))
  obtain ⟨c, hc0, hce⟩ := h0
  obtain ⟨x, hx, hxn⟩ := hce.exists_hasEigenvector
  let P := Module.End.eigenspace (T : E →ₗ[ℂ] E) c
  have hxP : x ∈ P := hx
  haveI : FiniteDimensional ℂ P := ContinuousLinearMap.finite_dimensional_eigenspace ht c hc0
  haveI : Nontrivial P := ⟨⟨x, hxP⟩, 0, fun h => hxn (congrArg Subtype.val h)⟩
  have hinv (g : G) (y : E) (hy : y ∈ P) : U g y ∈ P := by
    change _ ∈ Module.End.eigenspace _ _ at hy ⊢
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    change T (U g y) = _
    rw [← hcomm, show T y = c • y from hy, map_smul]
  have hcont (y : E) (hy : y ∈ P) : Continuous (fun g => U g y) := by
    let F : C(G × G, E) := ⟨fun p => ⟪w p.1, y⟫ • w (p.2 * p.1),
      ((hw.comp continuous_fst).inner continuous_const).smul (hw.comp (continuous_snd.mul continuous_fst))⟩
    have hFi := F.curry.continuous.integrable_of_hasCompactSupport (μ := Measure.haar) (HasCompactSupport.of_compactSpace _)
    have hh (g : G) : U g (T y) = (∫ t, F.curry t ∂Measure.haar) g := by
      rw [ContinuousMap.integral_apply hFi, heval, ← (U g).integral_comp_comm]
      apply integral_congr_ae
      filter_upwards with t
      rw [map_smul, huw]
      rfl
    have hTc : Continuous (fun g => U g (T y)) := by
      simpa only [hh] using (∫ t, F.curry t ∂Measure.haar).continuous
    have hey : T y = c • y := Module.End.mem_eigenspace_iff.mp hy
    simp only [hey, map_smul] at hTc
    have heq : (fun g => c⁻¹ • (c • U g y)) = fun g => U g y := by
      funext g
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [← heq]
    exact hTc.const_smul c⁻¹
  have hnon : ∃ g, U g x ≠ x := by
    by_contra! hfix
    have hz (t : G) : ⟪w t, x⟫ = 0 := by
      change ⟪U t (U z v - v), x⟫ = 0
      rw [hin, hfix, inner_sub_left, hin, hfix, sub_self]
    have hTx : T x = 0 := by simp [heval, hz]
    have hey : T x = c • x := Module.End.mem_eigenspace_iff.mp hxP
    exact hxn ((smul_eq_zero.mp (hey.symm.trans hTx)).resolve_left hc0)
  obtain ⟨g, hg⟩ := hnon
  let L (a : G) : P →ₗᵢ[ℂ] P :=
    { toLinearMap := (U a).toLinearMap.restrict (fun y hy => hinv a y hy)
      norm_map' := fun y => (U a).norm_map y }
  have L1 (y : P) : L 1 y = y := Subtype.ext (h1 y)
  have Lm (a b : G) (y : P) : L (a * b) y = L a (L b y) := Subtype.ext (hm a b y)
  have Lc (y : P) : Continuous (fun a => L a y) := (hcont y y.property).subtype_mk _
  have Lne : L g (⟨x, hxP⟩ : P) ≠ ⟨x, hxP⟩ := fun h => hg (congrArg Subtype.val h)
  obtain ⟨n, hn, r, hr, hrg⟩ := unitary_of_isometries L L1 Lm Lc Lne
  exact ⟨n, hn, r, hr, g, hrg⟩

lemma compact_unitary {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {z : G} (hz : z ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : G →* Matrix.unitaryGroup (Fin n) ℂ, Continuous r ∧ ∃ g, r g ≠ 1 := by
  borelize G
  let μ := Measure.haar (G := G)
  let E := ↥(Lp ℂ 2 μ)
  let U (g : G) : E →ₗᵢ[ℂ] E :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun t => g⁻¹ * t) (measurePreserving_mul_left μ g⁻¹)
  have uae (g : G) (x : E) : (U g x : G → ℂ) =ᵐ[μ] fun t => x (g⁻¹ * t) :=
    Lp.coeFn_compMeasurePreserving _ _
  have h1 (x : E) : U 1 x = x := by
    apply Lp.ext
    filter_upwards [uae 1 x] with t ht
    simpa using ht
  have hm (g h : G) (x : E) : U (g * h) x = U g (U h x) := by
    apply Lp.ext
    filter_upwards [uae (g * h) x, uae g (U h x),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (uae h x)] with t ht hu hv
    simp only [Function.comp_apply] at hv
    rw [ht, hu, hv, mul_inv_rev, mul_assoc]
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := z⁻¹)) (isClosed_singleton (x := (1 : G))) (by simpa using hz)
  let k : C(G, ℂ) := ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩
  let v := ContinuousMap.toLp 2 μ ℂ k
  let F : C(G × G, ℂ) := ⟨fun p => k (p.1⁻¹ * p.2), k.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩
  have hF (g : G) : U g v = ContinuousMap.toLp 2 μ ℂ (F.curry g) := by
    apply Lp.ext
    filter_upwards [uae g v, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (F.curry g),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ k)] with t h₁ h₂ h₃
    rw [h₁, h₂]
    exact h₃
  apply finite_rep_from_orbit U h1 hm (z := z) (v := v)
  · intro he
    rw [hF] at he
    have hk := (ContinuousMap.toLp_inj μ).mp he
    have h := congrArg (fun f : C(G, ℂ) => f 1) hk
    change k (z⁻¹ * 1) = k 1 at h
    have h0 : f z⁻¹ = 0 := hf0 (by simp)
    have h₁ : f 1 = 1 := hf1 (by simp)
    simp [k, h0, h₁] at h
  · simp only [hF]
    exact (ContinuousMap.toLp 2 μ ℂ).continuous.comp F.curry.continuous

lemma proper_cocompact_example :
    (∃ (G : Type) (grp : Group G) (topology : TopologicalSpace G),
      letI : Group G := grp
      letI : TopologicalSpace G := topology
      IsTopologicalGroup G ∧ T2Space G ∧ LocallyCompactSpace G ∧
        ¬ IsMulCommutative G ∧ ¬ CompactSpace G ∧
        (∃ N : Subgroup G, N ≠ ⊤ ∧ N.Normal ∧ IsCocompact N)) := by
  let P := Equiv.Perm (Fin 3)
  letI : TopologicalSpace P := ⊥
  letI : DiscreteTopology P := ⟨rfl⟩
  let G := Multiplicative ℤ × P
  letI grp : Group G := inferInstance
  letI t : TopologicalSpace G := inferInstance
  refine ⟨G, grp, t, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro h
    let a : P := Equiv.swap 0 1
    let b : P := Equiv.swap 1 2
    have hab := h.is_comm.comm ((1, a) : G) ((1, b) : G)
    have he := congrArg (fun x : G => x.2 0) hab
    change a (b 0) = b (a 0) at he
    exact (by decide : a (b 0) ≠ b (a 0)) he
  · intro h
    letI := h
    have hc : CompactSpace (Multiplicative ℤ) :=
      (show Function.Surjective (Prod.fst : G → Multiplicative ℤ) from fun x => ⟨(x, 1), rfl⟩).compactSpace continuous_fst
    letI := hc
    haveI : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
    exact not_finite (Multiplicative ℤ)
  · let f : G →* P := MonoidHom.snd _ _
    have hf : Function.Surjective f := fun x => ⟨(1, x), rfl⟩
    refine ⟨f.ker, ?_, inferInstance, ?_, ?_⟩
    · intro h
      have hm : ((1, Equiv.swap 0 1) : G) ∈ f.ker := by simp [h]
      have he : (Equiv.swap (0 : Fin 3) 1 : P) = 1 := hm
      have hz := congrArg (fun x : P => x 0) he
      exact (by decide : (Equiv.swap (0 : Fin 3) 1) 0 ≠ (1 : P) 0) hz
    · exact isClosed_singleton.preimage continuous_snd
    · let e := QuotientGroup.quotientKerEquivOfSurjective f hf
      letI : Finite (G ⧸ f.ker) := Finite.of_injective e e.injective
      infer_instance
end OMA

open OMA.S_mo_140990

theorem OMA.solution : type_of% @OMA.S_mo_140990.main := by
  refine ⟨?_, OMA.proper_cocompact_example⟩
  intro G _ _ _ _ _
  constructor
  · intro H hH
    exact OMA.closed_core_criterion H (hH.elim And.left And.left)
  · constructor
    · rintro ⟨N, hN, hn, hclosed, hcompact⟩
      letI := hn
      letI := hclosed
      letI := hcompact
      obtain ⟨x, hx⟩ : ∃ x : G, x ∉ N := by
        by_contra! h
        exact hN (top_unique fun x _ => h x)
      have hq : QuotientGroup.mk x ≠ (1 : G ⧸ N) := fun h => hx ((QuotientGroup.eq_one_iff x).mp h)
      obtain ⟨n, hpos, r, hr, g, hg⟩ := OMA.compact_unitary hq
      refine ⟨n, hpos, r.comp (QuotientGroup.mk' N), hr.comp QuotientGroup.continuous_mk, ?_, ?_⟩
      · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
        exact ⟨a, hg⟩
      · exact OMA.cover_of_compact N r
    · rintro ⟨n, _, r, hr, ⟨g, hg⟩, hcover⟩
      refine ⟨r.ker, ?_, inferInstance, isClosed_singleton.preimage hr, OMA.compact_of_cover r hcover⟩
      intro he
      apply hg
      exact MonoidHom.mem_ker.mp (show g ∈ r.ker by rw [he]; exact Subgroup.mem_top g)