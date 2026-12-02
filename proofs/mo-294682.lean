import OMAStatements.S_mo_294682
import Mathlib

namespace OMA.S_mo_294682

open Bundle

theorem solution_aux : type_of% @OMA.S_mo_294682.main := by
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  have hf_cont : Continuous (fun z : TotalSpace F E => ‖z.2‖ ^ 2) := by
    have heq : (fun z : TotalSpace F E => ‖z.2‖ ^ 2) = fun z => @inner ℝ _ _ z.2 z.2 := by
      funext z
      exact (real_inner_self_eq_norm_sq z.2).symm
    rw [heq]
    exact Continuous.inner_bundle (F := F) (E := E) continuous_id continuous_id
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf_cont.comp continuous_subtype_val, fun K hK => ?_⟩
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R0 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hK_le : ∀ y ∈ K, y ≤ R := fun y hy => by
    have h1 : dist y 0 ≤ R0 := hR0 hy
    rw [Real.dist_eq, sub_zero] at h1
    exact le_trans (le_abs_self y) (le_trans h1 (le_max_left _ _))
  have hloc : ∀ x : B, ∃ (C : ℝ) (U : Set B),
      0 < C ∧ IsClosed U ∧ U ∈ nhds x ∧ U ⊆ (trivializationAt F E x).baseSet ∧
      ∀ y ∈ U, ‖(trivializationAt F E x).continuousLinearMapAt ℝ y‖ ≤ C := by
    intro x
    obtain ⟨C, hCpos, hCev⟩ := eventually_norm_trivializationAt_lt F E x
    have hbase : (trivializationAt F E x).baseSet ∈ nhds x :=
      (trivializationAt F E x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
    have hmem : {y | ‖(trivializationAt F E x).continuousLinearMapAt ℝ y‖ < C} ∩
        (trivializationAt F E x).baseSet ∈ nhds x :=
      Filter.inter_mem hCev hbase
    obtain ⟨U, ⟨hUmem, hUclosed⟩, hUsub⟩ := (closed_nhds_basis x).mem_iff.mp hmem
    refine ⟨C, U, hCpos, hUclosed, hUmem, fun y hy => (hUsub hy).2,
      fun y hy => le_of_lt (hUsub hy).1⟩
  choose C U hCpos hUclosed hUmem hUsub hCbound using hloc
  have hcov : (Set.univ : Set B) ⊆ ⋃ x : B, interior (U x) := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hUmem y)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior) hcov
  let P : B → Set (TotalSpace F E) := fun x =>
    (trivializationAt F E x).toPartialHomeomorph.symm ''
      (U x ×ˢ Metric.closedBall (0 : F) (C x * Real.sqrt R))
  have hP_compact : ∀ x : B, IsCompact (P x) := fun x => by
    have hdom : IsCompact (U x ×ˢ Metric.closedBall (0 : F) (C x * Real.sqrt R)) :=
      (hUclosed x).isCompact.prod (isCompact_closedBall _ _)
    have hsub_t : U x ×ˢ Metric.closedBall (0 : F) (C x * Real.sqrt R) ⊆
        (trivializationAt F E x).target := by
      rintro ⟨y, v⟩ ⟨hy, _⟩
      rw [Trivialization.target_eq]
      exact ⟨hUsub x hy, trivial⟩
    exact hdom.image_of_continuousOn
      ((trivializationAt F E x).toPartialHomeomorph.continuousOn_symm.mono hsub_t)
  have hUnion_compact : IsCompact (⋃ x ∈ t, P x) :=
    t.isCompact_biUnion fun x _ => hP_compact x
  have hBR_sub : {z : TotalSpace F E | ‖z.2‖ ^ 2 ≤ R} ⊆ ⋃ x ∈ t, P x := by
    intro z hz
    have hy : z.1 ∈ ⋃ x ∈ t, interior (U x) := ht (Set.mem_univ z.1)
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨x, hxt, hyint⟩ := hy
    have hyU : z.1 ∈ U x := interior_subset hyint
    have hybase : z.1 ∈ (trivializationAt F E x).baseSet := hUsub x hyU
    have hzsrc : z ∈ (trivializationAt F E x).source := by
      rw [Trivialization.source_eq]
      exact hybase
    refine Set.mem_iUnion₂.mpr ⟨x, hxt, ?_⟩
    refine ⟨(trivializationAt F E x) z, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simpa [(trivializationAt F E x).coe_fst hzsrc] using hyU
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h2 : ((trivializationAt F E x) z).2 =
            (trivializationAt F E x).continuousLinearMapAt ℝ z.1 z.2 := by
          rw [Trivialization.continuousLinearMapAt_apply,
            Trivialization.linearMapAt_def_of_mem _ hybase]
          rfl
        rw [h2]
        have hnz : ‖z.2‖ ≤ Real.sqrt R := by
          rw [← Real.sqrt_sq (norm_nonneg z.2)]
          exact Real.sqrt_le_sqrt hz
        calc ‖(trivializationAt F E x).continuousLinearMapAt ℝ z.1 z.2‖
            ≤ ‖(trivializationAt F E x).continuousLinearMapAt ℝ z.1‖ * ‖z.2‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C x * Real.sqrt R :=
              mul_le_mul (hCbound x z.1 hyU) hnz (norm_nonneg _) (le_of_lt (hCpos x))
    · exact (trivializationAt F E x).toPartialHomeomorph.left_inv hzsrc
  have hpre_compact : IsCompact ({z : TotalSpace F E | ‖z.2‖ ^ 2 ∈ K} ∩ S) := by
    have hclosed : IsClosed ({z : TotalSpace F E | ‖z.2‖ ^ 2 ∈ K} ∩ S) :=
      (hK.isClosed.preimage hf_cont).inter hS
    have hsub : {z : TotalSpace F E | ‖z.2‖ ^ 2 ∈ K} ∩ S ⊆ ⋃ x ∈ t, P x := fun z hz =>
      hBR_sub (hK_le _ hz.1)
    exact hUnion_compact.of_isClosed_subset hclosed hsub
  have heq_pre : ((fun z : S => ‖z.1.2‖ ^ 2) ⁻¹' K) =
      (Subtype.val : S → TotalSpace F E) ⁻¹' ({z : TotalSpace F E | ‖z.2‖ ^ 2 ∈ K} ∩ S) := by
    ext ⟨z, hz⟩
    simp
  rw [heq_pre]
  exact hS.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hpre_compact

end OMA.S_mo_294682

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := OMA.S_mo_294682.solution_aux
