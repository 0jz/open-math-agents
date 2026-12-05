import OMAStatements.S_mo_164432

open MeasureTheory Filter
open scoped Topology

namespace OMA.HaarDifferential

abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)

lemma comp_inv {m : ℕ} {G : Type} [Group G] [MulAction G (V m)]
    (h : ∀ g : G, ContDiff ℝ 1 (fun x : V m => g • x)) (g : G) (x : V m) :
    (fderiv ℝ (fun y : V m => g⁻¹ • y) (g • x)).comp
      (fderiv ℝ (fun y : V m => g • y) x) = ContinuousLinearMap.id ℝ (V m) := by
  have hd (a : G) (z : V m) := ((h a).differentiable (by norm_num)).differentiableAt.hasFDerivAt (x := z)
  have hc := (hd g⁻¹ (g • x)).comp x (hd g x)
  have hi : fderiv ℝ (fun y : V m => y) x = ContinuousLinearMap.id ℝ (V m) :=
    (hasFDerivAt_id x).fderiv
  simpa only [Function.comp_def, inv_smul_smul, hi] using hc.fderiv.symm

end OMA.HaarDifferential

open OMA.HaarDifferential OMA.S_mo_164432

theorem OMA.solution : type_of% @OMA.S_mo_164432.main := by
  intro m G _ _ _ _ _ _ _ _ μ _ _ h hc
  change HasFDerivAt (F μ) (ContinuousLinearMap.id ℝ (V m)) 0
  let A (g : G) (x : V m) := fderiv ℝ (fun y : V m => g • y) x
  let B (g : G) := A g⁻¹ (g • 0)
  have hB₁ (g : G) : (B g).comp (A g 0) = ContinuousLinearMap.id ℝ (V m) := comp_inv h g 0
  have hB₂ (g : G) : (A g 0).comp (B g) = ContinuousLinearMap.id ℝ (V m) := by
    simpa only [inv_inv, inv_smul_smul] using comp_inv h g⁻¹ (g • (0 : V m))
  have hB (g : G) : (D g : V m →L[ℝ] V m).inverse = B g :=
    ContinuousLinearMap.inverse_eq (hB₂ g) (hB₁ g)
  have cb : Continuous B := by
    exact hc.comp (continuous_inv.prodMk (continuous_id.smul continuous_const))
  let f (x : V m) (g : G) := B g (g • x)
  let f' (x : V m) (g : G) := (B g).comp (A g x)
  have cf (x : V m) : Continuous (f x) := cb.clm_apply (continuous_id.smul continuous_const)
  have cd : Continuous (fun p : G × V m => f' p.2 p.1) :=
    (cb.comp continuous_fst).clm_comp hc
  have df (g : G) (x : V m) : HasFDerivAt (fun y => f y g) (f' x g) x :=
    (B g).hasFDerivAt.comp x ((h g).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  obtain ⟨C, hC⟩ := ((isCompact_univ.prod (isCompact_closedBall (0 : V m) 1)).image cd.norm).bddAbove
  have hbound : ∀ᵐ g ∂μ, ∀ x ∈ Metric.closedBall (0 : V m) 1, ‖f' x g‖ ≤ (fun _ : G => C) g :=
    Eventually.of_forall (fun g x hx => hC ⟨(g,x), ⟨Set.mem_univ g, hx⟩, rfl⟩)
  have hzero : f' 0 = fun _ => ContinuousLinearMap.id ℝ (V m) := funext hB₁
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.closedBall_mem_nhds (0 : V m) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun x => (cf x).aestronglyMeasurable)
    ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by rw [hzero]; exact aestronglyMeasurable_const) hbound (integrable_const C)
    (Eventually.of_forall fun g x _ => df g x)
  have hu : μ.real Set.univ = 1 := by simp [Measure.real]
  have hf : F μ = fun x : V m => ∫ g, f x g ∂μ := by
    funext x
    unfold F
    simp only [hB, f]
  rw [hf]
  simpa only [hzero, integral_const, hu, one_smul] using hh
