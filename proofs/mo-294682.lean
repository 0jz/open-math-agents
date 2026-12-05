import OMAStatements.S_mo_294682
import Mathlib

open Bundle Topology

/-- The squared fibre norm is continuous on the total space of a continuous Riemannian bundle. -/
theorem OMA.aux_cont (B F : Type) [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] :
    Continuous (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := by
  have h : Continuous (fun z : TotalSpace F E => inner ℝ z.2 z.2) :=
    Continuous.inner_bundle (F := F) (E := E) (b := fun z : TotalSpace F E => z.1)
      (v := fun z => z.2) (w := fun z => z.2) continuous_id continuous_id
  simpa [real_inner_self_eq_norm_sq] using h

/-- The disc bundles of a continuous Riemannian bundle over a compact Hausdorff base
are compact. -/
theorem OMA.aux_compact (B F : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] (r : ℝ) :
    IsCompact {z : TotalSpace F E | ‖z.2‖ ^ 2 ≤ r} := by
  have hN := OMA.aux_cont B F E
  have hπ : Continuous (TotalSpace.proj : TotalSpace F E → B) := FiberBundle.continuous_proj F E
  have key : ∀ b₀ : B, ∃ K ∈ 𝓝 b₀,
      IsCompact ({z : TotalSpace F E | ‖z.2‖ ^ 2 ≤ r} ∩ TotalSpace.proj ⁻¹' K) := by
    intro b₀
    obtain ⟨C, hC, hev⟩ := eventually_norm_trivializationAt_lt F E b₀
    have hU : (trivializationAt F E b₀).baseSet ∩
        {y | ‖(trivializationAt F E b₀).continuousLinearMapAt ℝ y‖ < C} ∈ 𝓝 b₀ :=
      Filter.inter_mem ((trivializationAt F E b₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' b₀)) hev
    obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset hU
    refine ⟨K, hK, ?_⟩
    have hcomp : IsCompact ((trivializationAt F E b₀).toOpenPartialHomeomorph.symm ''
        (K ×ˢ Metric.closedBall (0 : F) (C * (r + 1)))) := by
      apply IsCompact.image_of_continuousOn (hKc.isCompact.prod (isCompact_closedBall _ _))
      apply (trivializationAt F E b₀).toOpenPartialHomeomorph.continuousOn_symm.mono
      rw [(trivializationAt F E b₀).target_eq]
      exact Set.prod_mono (fun y hy => (hKU hy).1) (Set.subset_univ _)
    apply hcomp.of_isClosed_subset
    · exact (isClosed_le hN continuous_const).inter (hKc.preimage hπ)
    · rintro z ⟨hz, hzK⟩
      have hzb : z.proj ∈ (trivializationAt F E b₀).baseSet := (hKU hzK).1
      have hzs : z ∈ (trivializationAt F E b₀).source :=
        (trivializationAt F E b₀).mem_source.2 hzb
      refine ⟨(trivializationAt F E b₀) z, ⟨?_, ?_⟩,
        (trivializationAt F E b₀).symm_apply_apply hzs⟩
      · rw [(trivializationAt F E b₀).coe_fst' hzb]
        exact hzK
      · rw [mem_closedBall_zero_iff]
        have h1 : ((trivializationAt F E b₀) z).2 =
            (trivializationAt F E b₀).continuousLinearMapAt ℝ z.proj z.2 :=
          (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
            (e := trivializationAt F E b₀) hzb z.2).symm
        rw [h1]
        have h2 : ‖(trivializationAt F E b₀).continuousLinearMapAt ℝ z.proj‖ < C := (hKU hzK).2
        have h3 : ‖z.2‖ ≤ r + 1 := by
          have h4 : ‖z.2‖ ^ 2 ≤ r := hz
          nlinarith [sq_nonneg (‖z.2‖ - 1), sq_nonneg ‖z.2‖]
        calc ‖(trivializationAt F E b₀).continuousLinearMapAt ℝ z.proj z.2‖
            ≤ ‖(trivializationAt F E b₀).continuousLinearMapAt ℝ z.proj‖ * ‖z.2‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * (r + 1) := mul_le_mul h2.le h3 (norm_nonneg _) hC.le
  choose K hK hKc using key
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover K hK
  have hEq : {z : TotalSpace F E | ‖z.2‖ ^ 2 ≤ r} =
      ⋃ x ∈ t, ({z : TotalSpace F E | ‖z.2‖ ^ 2 ≤ r} ∩ TotalSpace.proj ⁻¹' K x) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have hmem : z.proj ∈ ⋃ x ∈ t, K x := by
        rw [ht]
        trivial
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨x, hx, hxz⟩ := hmem
      exact ⟨x, hx, hz, hxz⟩
    · rintro ⟨x, hx, hz, _⟩
      exact hz
  rw [hEq]
  exact t.isCompact_biUnion (fun x _ => hKc x)

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  have hN := OMA.aux_cont B F E
  have hprop : IsProperMap (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hN, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    apply (OMA.aux_compact B F E R).of_isClosed_subset (hK.isClosed.preimage hN)
    intro z hz
    have h5 := hR hz
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h5
    exact (le_abs_self _).trans h5
  exact hprop.comp hS.isClosedEmbedding_subtypeVal.isProperMap
