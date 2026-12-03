import OMAStatements.S_mo_403295
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff NNReal

namespace CrossedConjugacy

/-- The derivative in the vector-space variable is continuous in both variables. -/
private theorem continuousAt_fderiv_second
    {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H T : Type*} [TopologicalSpace H] [ChartedSpace H P]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {I : ModelWithCorners ℝ T H}
    [IsManifold I 1 P] {f : P → V → V} {q : P × V}
    (hf : ContMDiffAt (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) 1 (uncurry f) q) :
    ContinuousAt (fun z : P × V ↦ fderiv ℝ (f z.1) z.2) q := by
  have h : ContMDiffAt ((I.prod 𝓘(ℝ, V)).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) 1
      (uncurry fun (z : P × V) (y : V) ↦ f z.1 y) (q, q.2) :=
    hf.comp (q, q.2) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
  have h' := h.mfderiv (fun (z : P × V) (y : V) ↦ f z.1 y) Prod.snd
    (contMDiffAt_snd (p := q) :
      ContMDiffAt (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) 0 Prod.snd q) (by simp)
  simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using h'.continuousAt

/-- A compact parameter allows a pointwise neighborhood estimate to be made uniform. -/
private theorem eventually_uniform {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] {x : X} {p : X → K → Prop}
    (h : ∀ k, ∀ᶠ z : X × K in 𝓝 (x, k), p z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ k, p y k := by
  simpa only [Set.mem_univ, forall_const] using
    (isCompact_univ.eventually_forall_of_forall_eventually (fun k _ ↦ h k))

private theorem exists_closedBall_uniform
    {X V : Type*} [TopologicalSpace X] [MetricSpace V]
    {x : X} {o : V} {p : X → V → Prop}
    (h : ∀ᶠ z : X × V in 𝓝 (x, o), p z.1 z.2) :
    ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ v ∈ closedBall o r, p y v := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨r / 2, by positivity, eventually_of_mem hU fun y hy v hv ↦ ?_⟩
  have hv' : v ∈ W := hball (closedBall_subset_ball (div_lt_self hr (by norm_num)) hv)
  exact hUW (show (y, v) ∈ U ×ˢ W from ⟨hy, hv'⟩)

/-- If `A - id` is a contraction on a ball and small at its center, `A` has a unique
zero in the larger ball, with existence already in the smaller ball. -/
private theorem zero_of_lipschitz_error {V : Type*}
    [NormedAddCommGroup V] [CompleteSpace V] (A : V → V) (o : V)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsmall : ‖A o‖ ≤ r / 2)
    (hLip : ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
      ‖(A x - x) - (A y - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ∃ x ∈ closedBall o r, A x = 0 ∧ ∀ y ∈ closedBall o R, A y = 0 → y = x := by
  let T : V → V := fun x ↦ x - A x
  have hT : ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
      dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    have he : T x - T y = -((A x - x) - (A y - y)) := by dsimp [T]; abel
    rw [he, norm_neg]
    exact hLip x hx y hy
  have ho : o ∈ closedBall o r := mem_closedBall_self hr.le
  have hTR : MapsTo T (closedBall o r) (closedBall o r) := by
    intro x hx
    have hd := hT x (closedBall_subset_closedBall hrR hx) o (closedBall_subset_closedBall hrR ho)
    have hc : dist (T o) o = ‖A o‖ := by
      rw [dist_eq_norm, show T o - o = -A o by dsimp [T]; abel, norm_neg]
    have hx' : dist x o ≤ r := hx
    exact (dist_triangle (T x) (T o) o).trans (by linarith)
  let f := hTR.restrict T (closedBall o r) (closedBall o r)
  have hK : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (T (x : V)) (T (y : V)) ≤ (↑(1 / 2 : ℝ≥0) : ℝ) * dist (x : V) (y : V)
    simpa using hT (x : V) (closedBall_subset_closedBall hrR x.property)
      (y : V) (closedBall_subset_closedBall hrR y.property)
  let : CompleteSpace (closedBall o r) := isClosed_closedBall.completeSpace_coe
  let : Nonempty (closedBall o r) := ⟨⟨o, ho⟩⟩
  let x := hK.fixedPoint f
  have hx : T x = x := congrArg Subtype.val (hK.fixedPoint_isFixedPt (f := f))
  have hAx : A x = 0 := by
    change (x : V) - A x = x at hx
    simpa using (sub_eq_self.mp hx)
  refine ⟨x, x.property, hAx, fun y hy hAy ↦ ?_⟩
  have h := hT y hy x (closedBall_subset_closedBall hrR x.property)
  rw [show T y = y by simp [T, hAy], hx] at h
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

end CrossedConjugacy

open CrossedConjugacy

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_403295.main := by
  intro G Γ E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α hα φ hφ
  classical
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : IsTopologicalGroup Γ := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let e := chartAt F (1 : Γ)
  let o := e 1
  have hone : (1 : Γ) ∈ e.source := mem_chart_source F 1
  have ho : o ∈ e.target := e.map_source hone
  have heo : e.symm o = 1 := e.left_inv hone
  let T (ψ : C(G, Γ)) (g : G) (x : Γ) : Γ := ψ g * α g x * (φ g)⁻¹
  have hTmul (ψ : C(G, Γ)) (hψ : OMA.S_mo_403295.IsCrossedHom α ψ)
      (g h : G) (x : Γ) : T ψ (g * h) x = T ψ g (T ψ h x) := by
    simp [T, hψ g h, hφ g h, map_mul, mul_assoc]
  have hTbase (g : G) : T φ g 1 = 1 := by simp [T]
  have hφone : φ 1 = 1 := by
    have h : φ 1 = φ 1 * φ 1 := by simpa using hφ 1 1
    exact (mul_left_cancel (by simpa only [mul_one] using h) : (1 : Γ) = φ 1).symm
  have hTone (x : Γ) : T φ 1 x = x := by simp [T, hφone]

  -- Vary the two cocycle values independently when taking derivatives in the chart.
  let U (p : G × Γ × Γ) (x : F) : Γ := p.2.1 * α p.1 (e.symm x) * p.2.2⁻¹
  let B (p : G × Γ × Γ) (x : F) : F := e (U p x)
  let I := (𝓘(ℝ, E)).prod ((𝓘(ℝ, F)).prod 𝓘(ℝ, F))
  have hU (p : G × Γ × Γ) (x : F) (hx : x ∈ e.target) :
      ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 1 (uncurry U) (p, x) := by
    have he : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) 1 e.symm x :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, F)) (x := (1 : Γ)) x hx).contMDiffAt
        (e.open_target.mem_nhds hx)
    have ha : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 1
        (fun q : (G × Γ × Γ) × F ↦ α q.1.1 (e.symm q.2)) (p, x) :=
      (hα.of_le (show 1 ≤ ∞ by simp)).contMDiffAt.comp (p, x)
        (contMDiffAt_fst.fst.prodMk (he.comp (p, x) contMDiffAt_snd))
    exact (contMDiffAt_fst.snd.fst.mul ha).mul contMDiffAt_fst.snd.snd.inv
  have hB (p : G × Γ × Γ) (x : F) (hx : x ∈ e.target) (hy : U p x ∈ e.source) :
      ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) 1 (uncurry B) (p, x) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, F)) (x := (1 : Γ)) (U p x) hy).contMDiffAt
      (e.open_source.mem_nhds hy)).comp (p, x) (hU p x hx)
  have hBder (p : G × Γ × Γ) (x : F) (hx : x ∈ e.target) (hy : U p x ∈ e.source) :
      HasFDerivAt (B p) (fderiv ℝ (B p) x) x := by
    have h : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) 1 (B p) x :=
      (hB p x hx hy).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

  let Q (ψ : C(G, Γ)) (g : G) (x : F) : (G × Γ × Γ) × F := ((g, ψ g, φ g), x)
  have hQ : Continuous fun z : (C(G, Γ) × F) × G ↦ Q z.1.1 z.2 z.1.2 := by
    have hev : Continuous fun z : (C(G, Γ) × F) × G ↦ z.1.1 z.2 :=
      continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
    exact (continuous_snd.prodMk (hev.prodMk (φ.continuous.comp continuous_snd))).prodMk
      continuous_fst.snd
  let b (g : G) := B (g, φ g, φ g)
  let D (g : G) := fderiv ℝ (b g) o
  have hbase (g : G) : U (g, φ g, φ g) o = 1 := by
    change T φ g (e.symm o) = 1
    rw [heo, hTbase]
  have hbo (g : G) : b g o = o := by
    change e (U (g, φ g, φ g) o) = o
    rw [hbase]
  have hD (g : G) : HasFDerivAt (b g) (D g) o :=
    hBder (g, φ g, φ g) o ho (by rw [hbase]; exact hone)
  have hDcont : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro g
    have hc : Continuous (fun k : G ↦ ((φ, o), k)) := continuous_const.prodMk continuous_id
    have hq : Continuous fun k : G ↦ Q φ k o := hQ.comp hc
    have hd := continuousAt_fderiv_second (hB (g, φ g, φ g) o ho (by rw [hbase]; exact hone))
    exact hd.comp_of_eq (hq.continuousAt (x := g)) rfl
  have hDone : D 1 = ContinuousLinearMap.id ℝ F := by
    apply HasFDerivAt.fderiv
    apply (hasFDerivAt_id o).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds ho] with x hx
    change e (T φ 1 (e.symm x)) = x
    rw [hTone, e.right_inv hx]
  have hDmul (g h : G) : D (g * h) = (D g).comp (D h) := by
    have hdg : HasFDerivAt (b g) (D g) (b h o) := by rw [hbo]; exact hD g
    apply HasFDerivAt.fderiv
    apply (hdg.comp o (hD h)).congr_of_eventuallyEq
    have hh := (hU (h, φ h, φ h) o ho).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
    have hh' : ∀ᶠ x in 𝓝 o, U (h, φ h, φ h) x ∈ e.source :=
      hh.preimage_mem_nhds (e.open_source.mem_nhds (by change U (h, φ h, φ h) o ∈ _; rw [hbase]; exact hone))
    filter_upwards [hh'] with x hx
    change e (T φ (g * h) (e.symm x)) =
      e (T φ g (e.symm (e (T φ h (e.symm x)))))
    rw [e.left_inv hx, hTmul φ hφ]

  let L (ψ : C(G, Γ)) (g : G) (x : F) :=
    (D g⁻¹).comp (fderiv ℝ (B (g, ψ g, φ g)) x)
  have hLbase (g : G) : L φ g o = ContinuousLinearMap.id ℝ F := by
    change (D g⁻¹).comp (D g) = _
    rw [← hDmul, inv_mul_cancel, hDone]
  have hUcont (g : G) : ContinuousAt
      (fun z : (C(G, Γ) × F) × G ↦ U (Q z.1.1 z.2 z.1.2).1 z.1.2) ((φ, o), g) := by
    have hd := (hU (g, φ g, φ g) o ho).continuousAt
    exact hd.comp_of_eq (hQ.continuousAt (x := ((φ, o), g))) rfl
  have hBcont (g : G) : ContinuousAt
      (fun z : (C(G, Γ) × F) × G ↦ B (Q z.1.1 z.2 z.1.2).1 z.1.2) ((φ, o), g) := by
    have hd := (hB (g, φ g, φ g) o ho (by rw [hbase]; exact hone)).continuousAt
    exact hd.comp_of_eq (hQ.continuousAt (x := ((φ, o), g))) rfl
  have hLcont (g : G) : ContinuousAt
      (fun z : (C(G, Γ) × F) × G ↦ L z.1.1 z.2 z.1.2) ((φ, o), g) := by
    have hd := continuousAt_fderiv_second (hB (g, φ g, φ g) o ho (by rw [hbase]; exact hone))
    exact (hDcont.comp (continuous_inv.comp continuous_snd)).continuousAt.clm_comp
      (hd.comp_of_eq (hQ.continuousAt (x := ((φ, o), g))) rfl)

  have hLocal : ∀ᶠ z : C(G, Γ) × F in 𝓝 (φ, o), ∀ g : G,
      z.2 ∈ e.target ∧ U (g, z.1 g, φ g) z.2 ∈ e.source ∧
        ‖L z.1 g z.2 - ContinuousLinearMap.id ℝ F‖ < 1 / 2 := by
    apply eventually_uniform
    intro g
    have ht : ∀ᶠ z : (C(G, Γ) × F) × G in 𝓝 ((φ, o), g), z.1.2 ∈ e.target :=
      (continuous_fst.snd.continuousAt).preimage_mem_nhds (e.open_target.mem_nhds ho)
    have hs := (hUcont g).preimage_mem_nhds (e.open_source.mem_nhds (by rw [hbase]; exact hone))
    have hb : ball (ContinuousLinearMap.id ℝ F) (1 / 2) ∈ 𝓝 (L φ g o) := by
      rw [hLbase]
      exact ball_mem_nhds _ (by norm_num)
    have hL' := (hLcont g).preimage_mem_nhds hb
    filter_upwards [ht, hs, hL'] with z hz hy hl
    exact ⟨hz, hy, by simpa [dist_eq_norm] using hl⟩
  obtain ⟨R, hR, hLocalR⟩ := exists_closedBall_uniform (p := fun (ψ : C(G, Γ)) x ↦ ∀ g : G,
    x ∈ e.target ∧ U (g, ψ g, φ g) x ∈ e.source ∧
      ‖L ψ g x - ContinuousLinearMap.id ℝ F‖ < 1 / 2) hLocal
  have hOrbit : ∀ᶠ z : C(G, Γ) × F in 𝓝 (φ, o), ∀ g : G,
      B (g, z.1 g, φ g) z.2 ∈ ball o R := by
    apply eventually_uniform
    intro g
    have hb : ball o R ∈ 𝓝 (b g o) := by rw [hbo]; exact ball_mem_nhds o hR
    exact (hBcont g).preimage_mem_nhds hb
  obtain ⟨r', hr', hOrbitR⟩ :=
    exists_closedBall_uniform (p := fun (ψ : C(G, Γ)) x ↦ ∀ g : G,
      B (g, ψ g, φ g) x ∈ ball o R) hOrbit
  let r := min r' R
  have hr : 0 < r := lt_min hr' hR
  have hrR : r ≤ R := min_le_right _ _
  have hrr' : r ≤ r' := min_le_left _ _
  let W (ψ : C(G, Γ)) (g : G) (x : F) := D g⁻¹ (B (g, ψ g, φ g) x - o)
  have hSmall : ∀ᶠ ψ in 𝓝 φ, ∀ g : G, ‖W ψ g o‖ < r / 2 := by
    apply eventually_uniform
    intro g
    have hW : ContinuousAt (fun z : C(G, Γ) × G ↦ W z.1 z.2 o) (φ, g) := by
      have hprod : Continuous (fun z : C(G, Γ) × G ↦ ((z.1, o), z.2)) :=
        (continuous_fst.prodMk continuous_const).prodMk continuous_snd
      exact ((hDcont.comp (continuous_inv.comp continuous_snd)).continuousAt.clm_apply
        (((hBcont g).comp_of_eq (hprod.continuousAt (x := (φ, g))) rfl).sub continuousAt_const))
    have h0 : W φ g o = 0 := by
      change D g⁻¹ (b g o - o) = 0
      rw [hbo, sub_self, map_zero]
    have hb : ball (0 : F) (r / 2) ∈ 𝓝 (W φ g o) := by
      rw [h0]
      exact ball_mem_nhds _ (by positivity)
    filter_upwards [hW.preimage_mem_nhds hb] with z hz
    change W z.1 z.2 o ∈ ball 0 (r / 2) at hz
    simpa [ball_zero_eq] using hz

  -- Use Haar probability measure on the compact source group.
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let ν := Measure.haarMeasure K
  let μ := ν.inv
  let : IsProbabilityMeasure μ := ⟨by
    change ν.inv univ = 1
    rw [Measure.inv_apply, Set.inv_univ]
    exact Measure.haarMeasure_self (K₀ := K)⟩
  filter_upwards [hLocalR, hOrbitR, hSmall] with ψ hlocal horbit hsmall
  intro hψ
  let A (x : F) := ∫ g, W ψ g x ∂μ
  have hWint (x : F) (hx : x ∈ closedBall o R) : Integrable (fun g ↦ W ψ g x) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    apply continuous_iff_continuousAt.mpr
    intro g
    obtain ⟨hxt, hxs, _⟩ := hlocal x hx g
    have hc : Continuous (fun k : G ↦ ((ψ, x), k)) := continuous_const.prodMk continuous_id
    have hq : Continuous fun k : G ↦ Q ψ k x := hQ.comp hc
    have hd := (hB (g, ψ g, φ g) x hxt hxs).continuousAt
    exact (hDcont.comp continuous_inv).continuousAt.clm_apply
      ((hd.comp_of_eq (hq.continuousAt (x := g)) rfl).sub continuousAt_const)
  have hA0 : ‖A o‖ ≤ r / 2 := by
    simpa [A] using
      (norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun g ↦ (hsmall g).le))
  have hLip : ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
      ‖(A x - x) - (A y - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hW (g : G) : ∀ v ∈ closedBall o R,
        HasFDerivAt (fun z ↦ W ψ g z - z)
          (L ψ g v - ContinuousLinearMap.id ℝ F) v := by
      intro v hv
      obtain ⟨hvt, hvs, _⟩ := hlocal v hv g
      exact (((D g⁻¹).hasFDerivAt.comp v
        ((hBder (g, ψ g, φ g) v hvt hvs).sub_const o))).sub (hasFDerivAt_id v)
    have hbound (g : G) : ‖(W ψ g x - x) - (W ψ g y - y)‖ ≤
        (1 / 2 : ℝ) * ‖x - y‖ :=
      (convex_closedBall o R).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun v hv ↦ (hW g v hv).hasFDerivWithinAt)
        (fun v hv ↦ (hlocal v hv g).2.2.le) hy hx
    have hi₁ := hWint x hx
    have hi₂ := hWint y hy
    have hix : Integrable (fun g ↦ W ψ g x - x) μ := hi₁.sub (integrable_const x)
    have hiy : Integrable (fun g ↦ W ψ g y - y) μ := hi₂.sub (integrable_const y)
    have hEq : (A x - x) - (A y - y) =
        ∫ g, (W ψ g x - x) - (W ψ g y - y) ∂μ := by
      rw [integral_sub hix hiy,
        integral_sub hi₁ (integrable_const x), integral_sub hi₂ (integrable_const y)]
      simp [A]
    rw [hEq]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hbound))
  obtain ⟨x, hxr, hAx, hUnique⟩ := zero_of_lipschitz_error A o hr hrR hA0 hLip
  have hxR := closedBall_subset_closedBall hrR hxr
  let u := e.symm x
  have hfix (h : G) : T ψ h u = u := by
    let y := e (T ψ h u)
    have hys : T ψ h u ∈ e.source := (hlocal x hxR h).2.1
    have hyR : y ∈ closedBall o R :=
      ball_subset_closedBall (horbit x (closedBall_subset_closedBall hrr' hxr) h)
    have hey : e.symm y = T ψ h u := e.left_inv hys
    have hshift (g : G) : W ψ g y = D h (W ψ (g * h) x) := by
      have hDshift : (D h).comp (D (g * h)⁻¹) = D g⁻¹ := by
        rw [← hDmul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      change D g⁻¹ (e (T ψ g (e.symm y)) - o) =
        D h (D (g * h)⁻¹ (e (T ψ (g * h) u) - o))
      rw [hey, ← hTmul ψ hψ]
      exact (DFunLike.congr_fun hDshift _).symm
    have hAy : A y = 0 := by
      calc
        A y = ∫ g, D h (W ψ (g * h) x) ∂μ := integral_congr_ae (Eventually.of_forall hshift)
        _ = ∫ g, D h (W ψ g x) ∂μ := integral_mul_right_eq_self (fun g ↦ D h (W ψ g x)) h
        _ = D h (A x) := ContinuousLinearMap.integral_comp_comm (D h) (hWint x hxR)
        _ = 0 := by simp [hAx]
    exact hey.symm.trans (congrArg e.symm (hUnique y hyR hAy))
  refine ⟨u⁻¹, fun g ↦ ?_⟩
  calc
    ψ g = T ψ g u * φ g * (α g u)⁻¹ := by simp [T, mul_assoc]
    _ = (u⁻¹)⁻¹ * φ g * α g u⁻¹ := by rw [hfix, inv_inv, map_inv]
