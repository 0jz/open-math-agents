import OMAStatements.S_mo_179591

open scoped Bundle ContDiff Manifold NNReal ENNReal Topology
open Set Filter Manifold Bundle MeasureTheory

namespace OMA

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) 1 M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

lemma ascoli_derivative_bdd [CompactSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) :
    BddAbove (range fun x => ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x‖₊) := by
  letI (z : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) z) := normedAddCommGroupTangentSpaceVectorSpace z
  letI (z : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) z) := normedSpaceTangentSpaceVectorSpace z
  let I := 𝓘(ℝ, E)
  let D := fun x => ‖mfderiv I 𝓘(ℝ, ℝ) f x‖
  have hl : ∀ x : M, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, D y ≤ C := by
    intro x
    let e := extChartAt I x
    let g : E → ℝ := f ∘ e.symm
    have ht : e.target ∈ 𝓝 (e x) := extChartAt_target_mem_nhds x
    have hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 g e.target :=
      hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
    rw [contMDiffOn_iff_contDiffOn] at hg
    have hgc : ContinuousAt (fderiv ℝ g) (e x) :=
      (hg.contDiffAt ht).continuousAt_fderiv (by norm_num)
    have hgb : ∀ᶠ z in 𝓝 (e x), ‖fderiv ℝ g z‖ < ‖fderiv ℝ g (e x)‖ + 1 :=
      hgc.norm.eventually_lt continuousAt_const (by linarith)
    obtain ⟨K, hK, hKb⟩ := eventually_norm_mfderiv_extChartAt_lt I x
    refine ⟨(‖fderiv ℝ g (e x)‖ + 1) * K, by positivity, ?_⟩
    have hec : ContinuousAt e x := continuousAt_extChartAt x
    have hs : e.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
    filter_upwards [hec.preimage_mem_nhds hgb, hec.preimage_mem_nhds ht, hs, hKb] with y hy hyt hys hyK
    have heq : f =ᶠ[𝓝 y] g ∘ e := by
      filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds hys] with z hz
      exact (congrArg f (e.left_inv hz)).symm
    have heg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (e y) := by
      rw [mdifferentiableAt_iff_differentiableAt]
      exact (hg.contDiffAt (extChartAt_target_mem_nhds' hyt)).differentiableAt one_ne_zero
    have hey : MDifferentiableAt I 𝓘(ℝ, E) e y :=
      mdifferentiableAt_extChartAt (by simpa only [e, extChartAt_source] using hys)
    change ‖fderiv ℝ g (e y)‖ < ‖fderiv ℝ g (e x)‖ + 1 at hy
    let L : TangentSpace I y →L[ℝ] E := mfderiv I 𝓘(ℝ, E) e y
    have hL : ‖L‖ ≤ K := hyK.le
    have hD : mfderiv I 𝓘(ℝ, ℝ) f y = (fderiv ℝ g (e y)) ∘L L := by
      rw [heq.mfderiv_eq, mfderiv_comp y heg hey, mfderiv_eq_fderiv]
      rfl
    change ‖mfderiv I 𝓘(ℝ, ℝ) f y‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hv : NormedSpace.fromTangentSpace (f y) (mfderiv I 𝓘(ℝ, ℝ) f y v) = fderiv ℝ g (e y) (L v) := by
      exact congrArg (fun T : TangentSpace I y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f y) => T v) hD
    calc
      _ = ‖fderiv ℝ g (e y) (L v)‖ := norm_tangentSpace_vectorSpace.trans (congrArg (fun r : ℝ => ‖r‖) hv)
      _ ≤ ‖fderiv ℝ g (e y)‖ * ‖L v‖ := (fderiv ℝ g (e y)).le_opNorm _
      _ ≤ (‖fderiv ℝ g (e x)‖ + 1) * (K * ‖v‖) :=
        mul_le_mul hy.le ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v)))
          (norm_nonneg _) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hB : Bornology.IsBounded (D '' (univ : Set M)) := by
    apply Bornology.isBounded_image_of_isLocallyBounded_of_isCompact isCompact_univ
    intro x
    obtain ⟨C, hC, h⟩ := hl x
    refine ⟨{y | D y ≤ C}, h, ?_⟩
    apply (isCompact_Icc (a := (0 : ℝ)) (b := C)).isBounded.subset
    rintro z ⟨y, hy, rfl⟩
    exact ⟨by dsimp [D]; positivity, hy⟩
  obtain ⟨C, hC⟩ := hB.bddAbove
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  rintro z ⟨y, rfl⟩
  apply NNReal.coe_le_coe.mp
  change D y ≤ max C 0
  have hc : D y ≤ C := hC (mem_image_of_mem D (mem_univ y))
  exact hc.trans (le_max_left _ _)

lemma ascoli_riemannian_bound {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f)
    (hdf : ∀ x, ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x‖ ≤ 1) (x y : M) :
    edist (f y) (f x) ≤ riemannianEDist 𝓘(ℝ, E) x y := by
  let I := 𝓘(ℝ, E)
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, hγ0, hγ1, hγ, hL, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  let g := f ∘ γ
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g := hf.comp hγ
  apply lt_of_le_of_lt _ hL
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  calc
    edist (f y) (f x) = ‖g 1 - g 0‖ₑ := by simp [g, hγ0, hγ1, edist_eq_enorm_sub]
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin g (Icc 0 1) t‖ₑ := by
      apply enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ zero_le_one
      rw [← contMDiffOn_iff_contDiffOn]
      exact hg.contMDiffOn
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hum : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
        uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)
      have h : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (Icc 0 1) t =
          (mfderiv I 𝓘(ℝ, ℝ) f (γ t)) ∘L (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t) :=
        mfderiv_comp_mfderivWithin t (hf.mdifferentiableAt one_ne_zero)
          ((hγ.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt) hum
      let v : TangentSpace I (γ t) := mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1
      let w : TangentSpace 𝓘(ℝ, ℝ) (f (γ t)) := mfderiv I 𝓘(ℝ, ℝ) f (γ t) v
      let u : ℝ := NormedSpace.fromTangentSpace (f (γ t)) w
      have hval : derivWithin g (Icc 0 1) t = u := by
        calc
          _ = (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (Icc 0 1) t) (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
            rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin] <;> rfl
          _ = _ := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (g t) => L 1) h
      have hn : ‖u‖ ≤ ‖v‖ := calc
        _ = ‖w‖ := (norm_tangentSpace_vectorSpace (v := w)).symm
        _ ≤ ‖mfderiv I 𝓘(ℝ, ℝ) f (γ t)‖ * ‖v‖ := (mfderiv I 𝓘(ℝ, ℝ) f (γ t)).le_opNorm v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hdf (γ t)) (norm_nonneg v)
        _ = _ := one_mul _
      rw [hval]
      calc
        ‖u‖ₑ = ENNReal.ofReal ‖u‖ := (ofReal_norm u).symm
        _ ≤ ENNReal.ofReal ‖v‖ := ENNReal.ofReal_le_ofReal hn
        _ = ‖v‖ₑ := ofReal_norm v
end

lemma ascoli_totallyBounded {M : Type*} [MetricSpace M] [CompactSpace M] (A : Set C(M, ℝ))
    (hb : ∀ a ∈ A, ∀ x, a x ∈ Icc (0 : ℝ) 2)
    (he : Equicontinuous fun a : A => (a.val : M → ℝ)) : TotallyBounded A := by
  let F : C(M, ℝ) → BoundedContinuousFunction M ℝ := BoundedContinuousFunction.mkOfCompact
  have hF : Isometry F := fun _ _ => rfl
  have hC := BoundedContinuousFunction.arzela_ascoli (Icc (0 : ℝ) 2) isCompact_Icc (F '' A)
    (by rintro _ x ⟨a, ha, rfl⟩; exact hb a ha x)
    (by
      let G : (F '' A : Set (BoundedContinuousFunction M ℝ)) → A := fun b =>
        ⟨b.property.choose, b.property.choose_spec.1⟩
      have hG : ∀ b, F (G b).val = b.val := fun b => b.property.choose_spec.2
      have hh := he.comp G
      convert hh using 1
      funext b x
      exact congrArg (fun k : BoundedContinuousFunction M ℝ => k x) (hG b).symm)
  exact (totallyBounded_image_iff hF.isUniformInducing).mp (hC.totallyBounded.subset subset_closure)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_179591.main := by
  intro n M _ _ _ _ _ _ hR ε hε hε1 A δ hδ
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let I := 𝓘(ℝ, E)
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    obtain ⟨g, hg, hgg⟩ := hR.exists_contMDiff
    exact ⟨g, hg.continuous, hgg⟩
  have hA : ∀ a ∈ A, (∀ x, a x ∈ Icc (0 : ℝ) 2) ∧
      ∀ x y, edist (a y) (a x) ≤ riemannianEDist I x y := by
    intro a ha
    obtain ⟨haS, haN⟩ := (show ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => a x) ∧
      OMA.S_mo_179591.c1Norm n (a - 1) < ε from ha)
    let b : C(M, ℝ) := a - 1
    have hbS : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x => b x) := by
      change ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x => a x - 1)
      exact (haS.of_le (by simp)).sub contMDiff_const
    change ‖b‖ + (↑(⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) (fun y => b y) x‖₊) : ℝ) < ε at haN
    constructor
    · intro x
      have hbx := ContinuousMap.norm_coe_le_norm b x
      have hbN : ‖b‖ < ε := by
        have hn : (0 : ℝ) ≤ ↑(⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) (fun y => b y) x‖₊) := by positivity
        linarith
      change ‖a x - 1‖ ≤ ‖b‖ at hbx
      rw [Real.norm_eq_abs, abs_le] at hbx
      exact ⟨by linarith [hbx.1], by linarith [hbx.2]⟩
    · have hbB := OMA.ascoli_derivative_bdd hbS
      have hbD : ∀ x, ‖mfderiv I 𝓘(ℝ, ℝ) (fun y => b y) x‖ ≤ 1 := by
        intro x
        have hh := le_ciSup hbB x
        have hh' : ‖mfderiv I 𝓘(ℝ, ℝ) (fun y => b y) x‖ ≤
            (↑(⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) (fun y => b y) x‖₊) : ℝ) := NNReal.coe_le_coe.mpr hh
        linarith [norm_nonneg b]
      intro x y
      have h := OMA.ascoli_riemannian_bound hbS hbD x y
      simpa only [b, ContinuousMap.sub_apply, ContinuousMap.one_apply, edist_eq_enorm_sub,
        sub_sub_sub_cancel_right] using h
  have hE : Equicontinuous fun a : A => (a.val : M → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro r hr
    filter_upwards [eventually_riemannianEDist_lt I x (c := ENNReal.ofReal r) (by positivity)] with y hy a
    have h := (hA a.val a.property).2 x y |>.trans_lt hy
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at h
    simpa only [dist_comm] using h
  have hT := OMA.ascoli_totallyBounded A (fun a ha => (hA a ha).1) hE
  obtain ⟨S, hSA, hSf, hcover⟩ := Metric.finite_approx_of_totallyBounded hT δ hδ
  refine ⟨hSf.toFinset, fun c hc => hSA (hSf.mem_toFinset.mp hc), ?_⟩
  intro a ha
  obtain ⟨c, hc, hac⟩ := Set.mem_iUnion₂.mp (hcover ha)
  exact ⟨c, hSf.mem_toFinset.mpr hc, hac⟩