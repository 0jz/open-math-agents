import OMAStatements.S_mo_124610

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hf_inj
  let F : Type := ↥(closure (range f))
  let g : H → F := fun x => ⟨f x, subset_closure ⟨x, rfl⟩⟩
  constructor
  · rintro ⟨d, htop, hg_iso⟩
    have hcomp : IsComplete (range g) := by
      letI := d
      exact (completeSpace_iff_isComplete_range hg_iso.isUniformInducing).mp inferInstance
    have hclosed_g_d : @IsClosed F d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (range g) := by
      letI := d
      exact hcomp.isClosed
    have hclosed_g : IsClosed (range g) := by
      change @IsClosed F (TopologicalSpace.induced Subtype.val inferInstance) (range g)
      rw [← htop]
      exact hclosed_g_d
    have hdense_g : Dense (range g) := by
      rw [dense_iff_inter_open]
      rintro U hU ⟨y, hyU⟩
      obtain ⟨V, hV, hUV⟩ := isOpen_induced_iff.mp hU
      have hyV : y.1 ∈ V := by rwa [← hUV] at hyU
      obtain ⟨z, hzV, ⟨x, hzx⟩⟩ := mem_closure_iff.mp y.2 V hV hyV
      refine ⟨g x, ?_, ⟨x, rfl⟩⟩
      rw [← hUV, Set.mem_preimage]
      change f x ∈ V
      rwa [hzx]
    have hrange_g : range g = univ := by
      rw [← hclosed_g.closure_eq, hdense_g.closure_eq]
    have hsurj_g : Function.Surjective g := Set.range_eq_univ.mp hrange_g
    have hrange_f : range f = closure (range f) := by
      ext y
      refine ⟨fun h => subset_closure h, fun hy => ?_⟩
      obtain ⟨x, hx⟩ := hsurj_g ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    refine ⟨?_, ?_⟩
    · have hg_emb_d : @IsEmbedding H F inferInstance
          d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace g := by
        letI := d
        exact hg_iso.isEmbedding
      have hg_emb : IsEmbedding g := by
        rwa [htop] at hg_emb_d
      exact IsEmbedding.subtypeVal.comp hg_emb
    · rw [hrange_f]
      exact isClosed_closure
  · rintro ⟨hf_emb, hf_closed⟩
    have hg_inj : Function.Injective g := fun x y hxy =>
      hf_inj (congrArg Subtype.val hxy)
    have hg_surj : Function.Surjective g := by
      intro ⟨y, hy⟩
      rw [hf_closed.closure_eq] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩
    let e : H ≃ F := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
    have hg_emb : IsEmbedding g := hf_emb.codRestrict _ _
    let he : H ≃ₜ F := hg_emb.toHomeomorphOfSurjective hg_surj
    have he_eq : (he : H → F) = g := rfl
    have he_symm_eq : (he.symm : F → H) = e.symm := rfl
    let d : MetricSpace F := MetricSpace.induced e.symm e.symm.injective inferInstance
    refine ⟨d, ?_, ?_⟩
    · calc d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          = TopologicalSpace.induced e.symm (inferInstance : TopologicalSpace H) := rfl
        _ = TopologicalSpace.induced he.symm (inferInstance : TopologicalSpace H) := rfl
        _ = (inferInstance : TopologicalSpace F) := he.symm.isInducing.eq_induced.symm
    · intro x y
      change edist (e.symm (g x)) (e.symm (g y)) = edist x y
      have hgx : e.symm (g x) = x := e.left_inv x
      have hgy : e.symm (g y) = y := e.left_inv y
      rw [hgx, hgy]
