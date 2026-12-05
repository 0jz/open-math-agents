import OMAStatements.S_mo_173567
open Set Filter MeasureTheory ContinuousMap
open scoped ContDiff Manifold
open OMA.S_mo_173567
namespace OMA
universe u
section
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type} [TopologicalSpace A] [CompactSpace A]

lemma pointwise_bilin_exists : ∃ B : C(A,E →L[ℝ] F) →L[ℝ] C(A,E) →L[ℝ] C(A,F),
    ∀ (a : C(A,E →L[ℝ] F)) (b : C(A,E)) (s : A), B a b s = a s (b s) := by
  let f (a : C(A,E →L[ℝ] F)) (b : C(A,E)) : C(A,F) :=
    ⟨fun s => a s (b s), a.continuous.clm_apply b.continuous⟩
  let L : C(A,E →L[ℝ] F) →ₗ[ℝ] C(A,E) →ₗ[ℝ] C(A,F) := LinearMap.mk₂ ℝ f
    (by intros; ext s; simp [f]) (by intros; ext s; simp [f])
    (by intros; ext s; simp [f]) (by intros; ext s; simp [f])
  have hL (a : C(A,E →L[ℝ] F)) (b : C(A,E)) : ‖L a b‖ ≤ 1 * ‖a‖ * ‖b‖ := by
    apply ((f a b).norm_le (by positivity)).2
    intro s
    change ‖a s (b s)‖ ≤ _
    simpa using (a s).le_opNorm (b s) |>.trans (mul_le_mul (a.norm_coe_le_norm s) (b.norm_coe_le_norm s) (norm_nonneg _) (norm_nonneg _))
  let B := LinearMap.mkContinuous₂ (E := C(A,E →L[ℝ] F)) (F := C(A,E)) (G := C(A,F))
    (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) L 1 hL
  refine ⟨?_, ?_⟩
  · exact B
  · intro a b s
    rfl

lemma superposition_derivative [ProperSpace E] {f : E → F} (hf : ContDiff ℝ 1 f)
    (B : C(A,E →L[ℝ] F) →L[ℝ] C(A,E) →L[ℝ] C(A,F))
    (hB : ∀ a b s, B a b s = a s (b s)) (p : C(A,E)) :
    HasFDerivAt (fun q : C(A,E) => (⟨f,hf.continuous⟩ : C(E,F)).comp q)
      (B ((⟨fderiv ℝ f, hf.continuous_fderiv (by simp)⟩ : C(E,E →L[ℝ] F)).comp p)) p := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let S := Metric.closedBall (0 : E) (‖p‖ + 1)
  have hu : UniformContinuousOn (fderiv ℝ f) S := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨δ, hδ, hdel⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [Metric.ball_mem_nhds p (lt_min zero_lt_one hδ)] with q hq
  have hq' : ‖q-p‖ < min 1 δ := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hB]
  have hqs := (q-p).norm_coe_le_norm s
  change ‖q s - p s‖ ≤ ‖q-p‖ at hqs
  have hmem (x : E) (hx : x ∈ Metric.closedBall (p s) ‖q-p‖) : x ∈ S := by
    have hx' : ‖x - p s‖ ≤ ‖q-p‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add x (p s)).trans (by linarith [p.norm_coe_le_norm s, (lt_min_iff.mp hq').1])
  have hp : p s ∈ Metric.closedBall (p s) ‖q-p‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hr := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x (_ : x ∈ Metric.closedBall (p s) ‖q-p‖) => (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (φ := fderiv ℝ f (p s)) (C := ε) (fun x hx => by
      have hxd : dist x (p s) < δ := (Metric.mem_closedBall.mp hx).trans_lt ((lt_min_iff.mp hq').2)
      simpa [dist_eq_norm] using (hdel x (hmem x hx) (p s) (hmem _ hp) hxd).le)
    (convex_closedBall _ _) hp (by simpa [Metric.mem_closedBall,dist_eq_norm] using hqs)
  exact hr.trans (mul_le_mul_of_nonneg_left hqs hε.le)

lemma superposition_nat [ProperSpace E] (n : ℕ) {f : E → F} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun p : C(A,E) => (⟨f,hf.continuous⟩ : C(E,F)).comp p) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_of_continuous_uncurry _ (hf.continuous.comp continuous_eval))
  | succ n ih =>
    have hf' : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ f) := ((contDiff_succ_iff_fderiv).mp hf).2.2
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (Nat.succ_pos n))
    obtain ⟨B,hB⟩ := pointwise_bilin_exists (A := A) (E := E) (F := F)
    have hd := superposition_derivative hf1 B hB
    change ContDiff ℝ ((n : WithTop ℕ∞) + 1) _
    apply contDiff_succ_iff_fderiv.mpr
    refine ⟨fun p => (hd p).differentiableAt, ?_, ?_⟩
    · intro h
      norm_num at h
    · have he : fderiv ℝ (fun p : C(A,E) => (⟨f,hf.continuous⟩ : C(E,F)).comp p) =
          fun p => B ((⟨fderiv ℝ f,hf'.continuous⟩ : C(E,E →L[ℝ] F)).comp p) := funext fun p => (hd p).fderiv
      rw [he]
      exact B.contDiff.comp (ih hf')

lemma superposition [ProperSpace E] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : C(A,E) => (⟨f,hf.continuous⟩ : C(E,F)).comp p) := by
  apply contDiff_infty.mpr
  intro n
  exact superposition_nat n (contDiff_infty.mp hf n)
end

lemma unit_invertible {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : B →L[ℝ] B} (h : IsUnit L) : L.IsInvertible := by
  obtain ⟨v,rfl⟩ := h
  let w : B →L[ℝ] B := ↑(v⁻¹)
  have hl (x : B) : w (v.val x) = x := DFunLike.congr_fun v.inv_mul x
  have hr (x : B) : v.val (w x) = x := DFunLike.congr_fun v.mul_inv x
  let e : B ≃ₗ[ℝ] B :=
    { toFun := v.val
      map_add' := v.val.map_add
      map_smul' := v.val.map_smul
      invFun := w
      left_inv := hl
      right_inv := hr }
  exact ⟨{ toLinearEquiv := e, continuous_toFun := v.val.continuous, continuous_invFun := w.continuous }, rfl⟩

lemma smooth_implicit_patch {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {H : A × B → B} (hH : ContDiff ℝ ∞ H) (a : A) (b : B)
    (hU : IsUnit ((fderiv ℝ H (a,b)) ∘SL ContinuousLinearMap.inr ℝ A B))
    {V : Set B} (hV : IsOpen V) (hb : b ∈ V) :
    ∃ (D : Set A) (g : A → B), IsOpen D ∧ a ∈ D ∧ ContDiffOn ℝ ∞ g D ∧ MapsTo g D V ∧
      ∀ x ∈ D, H (x,g x) = H (a,b) := by
  have hc : ContDiffAt ℝ ∞ H (a,b) := hH.contDiffAt
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.implicitFunction h0 (unit_invertible hU)
  have hg : ContDiffAt ℝ ∞ g a := hc.contDiffAt_implicitFunction h0 (unit_invertible hU)
  have hga : g a = b := hc.implicitFunction_apply_self h0 (unit_invertible hU)
  have he : ∀ᶠ x in nhds a, H (x,g x) = H (a,b) := hc.eventually_apply_implicitFunction h0 (unit_invertible hU)
  have hf1 : ∀ᶠ x in nhds a, ContDiffAt ℝ 1 g x := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  let P := fun z : A × B => (fderiv ℝ H z) ∘SL ContinuousLinearMap.inr ℝ A B
  have hP : Continuous P := ((ContinuousLinearMap.compL ℝ B (A × B) B).flip (ContinuousLinearMap.inr ℝ A B)).continuous.comp (hH.continuous_fderiv (by simp))
  have hPg : ContinuousAt (fun x => P (x,g x)) a := hP.continuousAt.comp (continuousAt_id.prodMk hg.continuousAt)
  have hUnits : ∀ᶠ x in nhds a, IsUnit (P (x,g x)) := by
    change (fun x => P (x,g x)) ⁻¹' {v | IsUnit v} ∈ nhds a
    apply hPg.preimage_mem_nhds (Units.isOpen.mem_nhds _)
    simpa [P,hga] using hU
  have hRange : ∀ᶠ x in nhds a, g x ∈ V := hg.continuousAt.preimage_mem_nhds (hV.mem_nhds (hga ▸ hb))
  rcases mem_nhds_iff.mp (he.and (hf1.and (hUnits.and hRange))) with ⟨D,hD,ho,ha⟩
  refine ⟨D,g,ho,ha,?_,fun x hx => (hD hx).2.2.2,fun x hx => (hD hx).1⟩
  intro x hx
  have hcx : ContDiffAt ℝ ∞ H (x,g x) := hH.contDiffAt
  have hux : (P (x,g x)).IsInvertible := unit_invertible (hD hx).2.2.1
  apply (ContDiffAt.congr_of_eventuallyEq (hcx.contDiffAt_implicitFunction h0 hux) ?_).contDiffWithinAt
  have hgraph : Tendsto (fun y => (y,g y)) (nhds x) (nhds (x,g x)) := continuousAt_id.prodMk (hD hx).2.1.continuousAt
  filter_upwards [hgraph.eventually (hcx.eventually_apply_eq_iff_implicitFunction h0 hux), ho.mem_nhds hx] with y hy hyD
  exact (hy.mp ((hD hyD).1.trans (hD hx).1.symm)).symm

abbrev Span := Icc (-1 : ℝ) 1
noncomputable def clamp : C(ℝ,Span) := ⟨projIcc (-1) 1 (by norm_num), continuous_projIcc⟩

lemma clamp_val {r : ℝ} (hr : r ∈ Span) : (clamp r : ℝ) = r := by
  change (projIcc (-1 : ℝ) 1 (by norm_num) r : ℝ) = r
  exact congrArg Subtype.val (projIcc_of_mem _ hr)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma primitive_exists :
    ∃ L : C(Span,E) →L[ℝ] C(Span,E), ∀ (p : C(Span,E)) (s : Span), L p s = ∫ r in 0..(s : ℝ), p (clamp r) := by
  let f (p : C(Span,E)) : C(Span,E) := ⟨fun s => ∫ r in 0..(s : ℝ), p (clamp r), by
    have hc : Continuous (fun r : ℝ => p (clamp r)) := p.continuous.comp clamp.continuous
    have hd : Continuous (fun b : ℝ => ∫ r in 0..b, p (clamp r)) := by
      apply continuous_iff_continuousAt.mpr
      intro b
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt
    exact hd.comp continuous_subtype_val⟩
  let L : C(Span,E) →ₗ[ℝ] C(Span,E) := {
    toFun := f
    map_add' := fun p q => by
      ext s
      exact intervalIntegral.integral_add ((p.continuous.comp clamp.continuous).intervalIntegrable _ _) ((q.continuous.comp clamp.continuous).intervalIntegrable _ _)
    map_smul' := fun c p => by
      ext s
      exact intervalIntegral.integral_smul c _ }
  have hL (p : C(Span,E)) : ‖L p‖ ≤ 1 * ‖p‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro s
    change ‖∫ r in 0..(s : ℝ), p (clamp r)‖ ≤ _
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (s : ℝ)) (C := ‖p‖) (fun r _ => p.norm_coe_le_norm (clamp r))
    simp only [sub_zero] at h
    have hs : |(s : ℝ)| ≤ 1 := abs_le.mpr s.property
    simpa [mul_comm] using h.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  exact ⟨L.mkContinuous 1 hL, fun p s => rfl⟩

lemma integrated_paths [ProperSpace E] {v : E → E} (hv : ContDiff ℝ ∞ v) {S : Set E} (hS : IsOpen S)
    {x : E} (hx : x ∈ S) :
    ∃ (D : Set (E × ℝ)) (g : E × ℝ → C(Span,E)), IsOpen D ∧ (x,0) ∈ D ∧ ContDiffOn ℝ ∞ g D ∧
      ∀ z ∈ D, (∀ s, g z s ∈ S) ∧ ∀ s : Span, g z s = z.1 + z.2 • ∫ r in 0..(s : ℝ), v (g z (clamp r)) := by
  obtain ⟨L,hL⟩ := primitive_exists (E := E)
  let c0 : E →ₗ[ℝ] C(Span,E) := {
    toFun := ContinuousMap.const Span
    map_add' := fun a b => by ext; rfl
    map_smul' := fun a b => by ext; rfl }
  let c := c0.mkContinuous 1 (fun y => (ContinuousMap.norm_le _ (by positivity)).2 (fun _ => by simp [c0]))
  let V : Set C(Span,E) := {p | MapsTo p univ S}
  have hV : IsOpen V := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hS
  let N := fun p : C(Span,E) => (⟨v,hv.continuous⟩ : C(E,E)).comp p
  have hv' : ContDiff ℝ ∞ N := superposition hv
  let H := fun j : (E × ℝ) × C(Span,E) => j.2 - c j.1.1 - j.1.2 • L (N j.2)
  have hH : ContDiff ℝ ∞ H := (contDiff_snd.sub (c.contDiff.comp (contDiff_fst.comp contDiff_fst))).sub
    ((contDiff_snd.comp contDiff_fst).smul (L.contDiff.comp (hv'.comp contDiff_snd)))
  have h0 : H ((x,0),c x) = 0 := by simp [H]
  have hInr : HasFDerivAt (fun p : C(Span,E) => ((x,0),p)) (ContinuousLinearMap.inr ℝ (E × ℝ) C(Span,E)) (c x) := by
    simpa using ((ContinuousLinearMap.inr ℝ (E × ℝ) C(Span,E)).hasFDerivAt (x := c x)).const_add ((x,0),0)
  have hid : (fderiv ℝ H ((x,0),c x)) ∘SL ContinuousLinearMap.inr ℝ (E × ℝ) C(Span,E) = 1 := by
    have hh : HasFDerivAt (fun p : C(Span,E) => p - c x) (1 : C(Span,E) →L[ℝ] C(Span,E)) (c x) := (hasFDerivAt_id _).sub_const _
    have hder := ((hH.differentiable (by simp) ((x,0),c x)).hasFDerivAt).comp (c x) hInr
    have hd : HasFDerivAt (fun p : C(Span,E) => p - c x)
         ((fderiv ℝ H ((x,0),c x)) ∘SL ContinuousLinearMap.inr ℝ (E × ℝ) C(Span,E)) (c x) := by
      simpa [H, Function.comp_def] using hder
    exact hd.unique hh
  have hunit : IsUnit ((fderiv ℝ H ((x,0),c x)) ∘SL ContinuousLinearMap.inr ℝ (E × ℝ) C(Span,E)) := by rw [hid]; exact isUnit_one
  obtain ⟨D,g,ho,ha,hg,hgV,he⟩ := smooth_implicit_patch hH (x,0) (c x) hunit hV (fun s _ => hx)
  refine ⟨D,g,ho,ha,hg,fun z hz => ⟨fun s => hgV hz (mem_univ s), fun s => ?_⟩⟩
  have eq := DFunLike.congr_fun ((he z hz).trans h0) s
  have eq' : g z s - z.1 - z.2 • (∫ r in 0..(s : ℝ), v (g z (clamp r))) = 0 := by
    simpa [H,hL,N,c,c0] using eq
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp eq') |>.trans (add_comm _ _)

lemma normalized_path_deriv {v : E → E} (hv : Continuous v) {p : C(Span,E)} {x : E} {t : ℝ}
    (h : ∀ s : Span, p s = x + t • ∫ r in 0..(s : ℝ), v (p (clamp r))) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => p (clamp r)) (t • v (p (clamp s))) s := by
  have hc : Continuous (fun r : ℝ => v (p (clamp r))) := hv.comp (p.continuous.comp clamp.continuous)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  apply (hd.const_smul t |>.const_add x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  simpa only [Pi.smul_apply, clamp_val (Ioo_subset_Icc_self hr)] using h (clamp r)
end

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M]

lemma cutoff_field [FiniteDimensional ℝ E] {v : E → E} {S : Set E} (ho : IsOpen S) (hv : ContDiffOn ℝ ∞ v S)
    {x : E} (hx : x ∈ S) : ∃ (V : Set E) (w : E → E), IsOpen V ∧ x ∈ V ∧ V ⊆ S ∧ ContDiff ℝ ∞ w ∧ EqOn w v V := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨ε/4, ε/2, by linarith, by linarith⟩
  let w := fun y => b y • v y
  have hs : Metric.closedBall x (ε/2) ⊆ S := fun y hy => hsub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)))
  refine ⟨Metric.ball x (ε/4),w,Metric.isOpen_ball,Metric.mem_ball_self (by linarith),?_,?_,?_⟩
  · exact fun y hy => hs (Metric.mem_closedBall.mpr (le_trans (Metric.mem_ball.mp hy).le (by linarith)))
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ S
    · exact b.contDiffAt.smul ((hv y hy).contDiffAt (ho.mem_nhds hy))
    · have hny : y ∉ Metric.closedBall x (ε/2) := fun h => hy (hs h)
      have hconst : ContDiffAt ℝ ∞ (fun _ : E => (0 : E)) y := contDiffAt_const
      have hclosed : IsClosed (Metric.closedBall x (ε/2)) := Metric.isClosed_closedBall
      apply hconst.congr_of_eventuallyEq
      filter_upwards [hclosed.isOpen_compl.mem_nhds hny] with z hz
      have hbz : b z = 0 := by
        apply Function.notMem_support.mp
        rw [b.support_eq]
        exact fun h => hz (Metric.ball_subset_closedBall h)
      simp [w,hbz]
  · intro y hy
    have hb := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [w,hb]

lemma chart_field (X : (p : M) → TangentSpace (𝓘(ℝ,E)) p)
    (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞ (fun p : M => (⟨p,X p⟩ : TangentBundle (𝓘(ℝ,E)) M))) (p : M) :
    let e := chartAt E p
    let I := 𝓘(ℝ,E)
    ContDiffOn ℝ ∞ (fun y : E => (mfderiv I I e (e.symm y)) (X (e.symm y))) e.target := by
  dsimp only
  let I := 𝓘(ℝ,E)
  let e := chartAt E p
  let sec : M → TangentBundle I M := fun q => ⟨q,X q⟩
  have he : ContMDiffOn I I ∞ e e.source := contMDiffOn_chart
  have hes : ContMDiffOn I I ∞ e.symm e.target := contMDiffOn_chart_symm
  have hu : UniqueMDiffOn I e.source := e.open_source.uniqueMDiffOn
  have ht := he.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  have hsec : ContMDiffOn I I.tangent ∞ sec (univ : Set M) := hX.contMDiffOn
  have hcomp := ht.comp (hsec.comp hes (mapsTo_univ _ _)) (fun y hy => e.map_target hy)
  apply contMDiffOn_iff_contDiffOn.mp
  have hsnd : ContMDiffOn I.tangent I ∞ (fun p : TangentBundle I E => p.snd) univ := (contMDiff_snd_tangentBundle_modelSpace E I).contMDiffOn
  refine (hsnd.comp hcomp (mapsTo_univ _ _)).congr ?_
  intro y hy
  have hye := e.map_target hy
  have hd := ((he _ hye).contMDiffAt (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
  change _ = (tangentMapWithin I I e e.source (sec (e.symm y))).snd
  rw [tangentMapWithin_eq_tangentMap (hu _ hye) hd]
  rfl

lemma chart_lift {p : M} {X : (p : M) → TangentSpace (𝓘(ℝ,E)) p} {η : ℝ → E} {t : ℝ}
    (ht : η t ∈ (chartAt E p).target)
    (h : HasDerivAt η ((mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,E)) (chartAt E p) ((chartAt E p).symm (η t))) (X ((chartAt E p).symm (η t)))) t) :
    HasMFDerivAt (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) ((chartAt E p).symm ∘ η) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X ((chartAt E p).symm (η t)))) := by
  let I := 𝓘(ℝ,E)
  let e := chartAt E p
  have he : ContMDiffOn I I ∞ e e.source := contMDiffOn_chart
  have hes : ContMDiffOn I I ∞ e.symm e.target := contMDiffOn_chart_symm
  have hd : OpenPartialHomeomorph.MDifferentiable I I e := ⟨he.mdifferentiableOn (by simp), hes.mdifferentiableOn (by simp)⟩
  have hs := ((hes _ ht).contMDiffAt (e.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hc := hs.hasMFDerivAt.comp t h.hasFDerivAt.hasMFDerivAt
  convert hc using 1
  apply ContinuousLinearMap.ext_ring
  let Q : E →L[ℝ] E := mfderiv I I e.symm (η t)
  let x : E := X (e.symm (η t))
  let z : E := (mfderiv I I e (e.symm (η t))) x
  change (1 : ℝ) • x = Q ((1 : ℝ) • z)
  rw [one_smul, one_smul]
  have hh := DFunLike.congr_fun (hd.symm_comp_deriv (e.map_target ht)) (X (e.symm (η t)))
  rw [e.right_inv ht] at hh
  exact hh.symm

lemma local_endpoints [FiniteDimensional ℝ E] (X : (p : M) → TangentSpace (𝓘(ℝ,E)) p)
    (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞ (fun p : M => (⟨p,X p⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    (p : M) (h0 : ∀ q : M, (q,(0 : ℝ)) ∈ maximalFlowDomain (E := E) X) :
    ∃ (W : Set (M × ℝ)) (F : M × ℝ → M), IsOpen W ∧ (p,0) ∈ W ∧
      ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,E)) ∞ F W ∧
      ∀ a ∈ W, ∃ J : Set ℝ, IsOpen J ∧ OrdConnected J ∧ 0 ∈ J ∧ a.2 ∈ J ∧
        ∃ γ : ℝ → M, γ 0 = a.1 ∧ γ a.2 = F a ∧ IsMIntegralCurveOn (I := 𝓘(ℝ,E)) γ X J := by
  let I := 𝓘(ℝ,E)
  let K := 𝓘(ℝ,ℝ)
  let e := chartAt E p
  obtain ⟨V,v,hVo,hm,hV,hv,hvX⟩ := cutoff_field e.open_target (chart_field X hX p) (e.map_source (mem_chart_source E p))
  obtain ⟨D,g,ho,hp,hg,hP⟩ := integrated_paths hv hVo hm
  let A := e.source ×ˢ (univ : Set ℝ)
  let Z := fun a : M × ℝ => (e a.1,2*a.2)
  let W := A ∩ Z ⁻¹' D
  let H := fun z : E × ℝ => g z (clamp (1/2))
  let F := fun a => e.symm (H (Z a))
  have he : ContMDiffOn I I ∞ e e.source := contMDiffOn_chart
  have hes : ContMDiffOn I I ∞ e.symm e.target := contMDiffOn_chart_symm
  have hscale : ContMDiff K K ∞ (fun t : ℝ => 2*t) := (contDiff_const.mul contDiff_id).contMDiff
  have hZ : ContMDiffOn (I.prod K) (I.prod K) ∞ Z A := he.prodMap hscale.contMDiffOn
  have hW : IsOpen W := hZ.continuousOn.isOpen_inter_preimage (e.open_source.prod isOpen_univ) ho
  have hd : ContMDiffOn (I.prod K) I ∞ H D := by
    let ev : C(Span,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (clamp (1/2))
    have hh : ContDiffOn ℝ ∞ H D := ev.contDiff.comp_contDiffOn hg
    have hId : ContMDiff (I.prod K) (𝓘(ℝ,E × ℝ)) ∞ (fun z : E × ℝ => (z.1,z.2)) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact hh.contMDiffOn.comp hId.contMDiffOn (fun _ h => h)
  refine ⟨W,F,hW,⟨⟨mem_chart_source E p, mem_univ _⟩, by simpa [Z,e] using hp⟩,
    hes.comp (hd.comp (hZ.mono inter_subset_left) (fun a ha => ha.2)) (fun a ha => hV ((hP _ ha.2).1 _)), ?_⟩
  rintro ⟨q,t⟩ ha
  have hqs : q ∈ e.source := ha.1.1
  have hqD : Z (q,t) ∈ D := ha.2
  let η := g (Z (q,t))
  have hηV (s : Span) : η s ∈ V := (hP _ hqD).1 s
  have hη0 : η (clamp 0) = e q := by
    have h := (hP _ hqD).2 (clamp 0)
    simpa [η,Z,clamp_val (show (0 : ℝ) ∈ Span by norm_num [Span])] using h
  by_cases ht : t = 0
  · subst t
    obtain ⟨J, hJo,hJc,hJ0,_,γ,hγ,hγX⟩ := h0 q
    refine ⟨J,hJo,hJc,hJ0,hJ0,γ,hγ, ?_,hγX⟩
    have h := (hP _ hqD).2 (clamp (1/2))
    change γ 0 = e.symm (η (clamp (1/2)))
    rw [show η (clamp (1/2)) = e q by simpa [η,Z] using h, e.left_inv hqs]
    exact hγ
  · let d := 2*t
    have hd0 : d ≠ 0 := mul_ne_zero (by norm_num) ht
    let J := (fun r : ℝ => r/d) ⁻¹' Ioo (-1 : ℝ) 1
    have hJo : IsOpen J := isOpen_Ioo.preimage (continuous_id.div_const _)
    have hJc : OrdConnected J := by
      have heq : (fun r : ℝ => r / d) = ⇑(DistribSMul.toLinearMap ℝ ℝ d⁻¹) := by
        funext r
        change r / d = d⁻¹ * r
        rw [div_eq_mul_inv, mul_comm]
      dsimp [J]
      rw [heq]
      exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage _).ordConnected
    have hJ0 : 0 ∈ J := by norm_num [J]
    have htd : t/d = 1/2 := by dsimp [d]; field_simp
    have hJt : t ∈ J := by change t/d ∈ Ioo (-1 : ℝ) 1; rw [htd]; norm_num
    let γ := fun r : ℝ => e.symm (η (clamp (r/d)))
    refine ⟨J,hJo,hJc,hJ0,hJt,γ,by simp [γ,hη0,e.left_inv hqs],by simp [γ,F,H,htd,η],?_⟩
    intro r hr
    have hG := (normalized_path_deriv hv.continuous (hP _ hqD).2 hr).scomp r ((hasDerivAt_id r).div_const d)
    have hval : HasDerivAt (fun r : ℝ => η (clamp (r/d))) (v (η (clamp (r/d)))) r := by
      simpa [Function.comp_def, show (Z (q,t)).2 = d from rfl, div_eq_mul_inv, smul_smul, inv_mul_cancel₀ hd0] using hG
    rw [hvX (hηV _)] at hval
    exact (chart_lift (hV (hηV _)) hval).hasMFDerivWithinAt

variable [T2Space M]
variable {X : (p : M) → TangentSpace (𝓘(ℝ,E)) p}

lemma curve_eqOn (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent 1 (fun p : M => (⟨p,X p⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    {J : Set ℝ} (ho : IsOpen J) (hc : OrdConnected J) {g k : ℝ → M} {s : ℝ} (hs : s ∈ J)
    (hg : IsMIntegralCurveOn (I := 𝓘(ℝ,E)) g X J) (hk : IsMIntegralCurveOn (I := 𝓘(ℝ,E)) k X J)
    (h : g s = k s) : EqOn g k J := by
  let B : Set J := {x | g x = k x}
  have hBclosed : IsClosed B := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn)
    (continuousOn_iff_continuous_domRestrict.mp hk.continuousOn)
  have hBopen : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    have he := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (hX.contMDiffAt)
      (hg.isMIntegralCurveAt (ho.mem_nhds r.property)) (hk.isMIntegralCurveAt (ho.mem_nhds r.property)) hr
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds he
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  have hBU := (show IsClopen B from ⟨hBclosed,hBopen⟩).eq_univ ⟨⟨s,hs⟩,h⟩
  intro r hr
  have : (⟨r,hr⟩ : J) ∈ B := hBU.symm ▸ mem_univ _
  exact this

lemma curve_paste (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent 1 (fun p : M => (⟨p,X p⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    {J K : Set ℝ} (hJ : IsOpen J) (hK : IsOpen K) (hJc : OrdConnected J) (hKc : OrdConnected K)
    {g k : ℝ → M} {s : ℝ} (hs : s ∈ J ∩ K)
    (hg : IsMIntegralCurveOn (I := 𝓘(ℝ,E)) g X J) (hk : IsMIntegralCurveOn (I := 𝓘(ℝ,E)) k X K)
    (h : g s = k s) : ∃ l, EqOn l g J ∧ EqOn l k K ∧ IsMIntegralCurveOn (I := 𝓘(ℝ,E)) l X (J ∪ K) := by
  classical
  let l := J.piecewise g k
  have hEq : EqOn g k (J ∩ K) := curve_eqOn hX (hJ.inter hK) (hJc.inter hKc) hs
    (hg.mono inter_subset_left) (hk.mono inter_subset_right) h
  have hlg : EqOn l g J := fun r hr => piecewise_eq_of_mem _ _ _ hr
  have hlk : EqOn l k K := by
    intro r hr
    by_cases hJr : r ∈ J
    · exact (hlg hJr).trans (hEq ⟨hJr,hr⟩)
    · exact piecewise_eq_of_notMem _ _ _ hJr
  refine ⟨l, hlg, hlk, IsMIntegralCurveAt.isMIntegralCurveOn ?_⟩
  intro r hr
  rcases hr with hr | hr
  · have he : l =ᶠ[nhds r] g := Filter.mem_of_superset (hJ.mem_nhds hr) hlg
    filter_upwards [(hg.isMIntegralCurveAt (hJ.mem_nhds hr)), he.eventuallyEq_nhds] with u hu hu'
    rw [hu'.eq_of_nhds]
    exact hu.congr_of_eventuallyEq hu'
  · have he : l =ᶠ[nhds r] k := Filter.mem_of_superset (hK.mem_nhds hr) hlk
    filter_upwards [(hk.isMIntegralCurveAt (hK.mem_nhds hr)), he.eventuallyEq_nhds] with u hu hu'
    rw [hu'.eq_of_nhds]
    exact hu.congr_of_eventuallyEq hu'
end

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace M] [ChartedSpace E M]
variable {X : (p : M) → TangentSpace (𝓘(ℝ,E)) p}

def trajRel (X : (p : M) → TangentSpace (𝓘(ℝ,E)) p) (a b : M × ℝ) : Prop :=
  ∃ J : Set ℝ, IsOpen J ∧ OrdConnected J ∧ -a.2 ∈ J ∧ -b.2 ∈ J ∧
    ∃ g : ℝ → M, g (-a.2) = a.1 ∧ g (-b.2) = b.1 ∧ IsMIntegralCurveOn (I := 𝓘(ℝ,E)) g X J

lemma traj_shift (a b : M × ℝ) (d : ℝ) : trajRel X (a.1,a.2+d) (b.1,b.2+d) ↔ trajRel X a b := by
  have aux (a b : M × ℝ) (d : ℝ) (h : trajRel X a b) : trajRel X (a.1,a.2+d) (b.1,b.2+d) := by
    obtain ⟨J,ho,hc,ha,hb,g,hga,hgb,hg⟩ := h
    refine ⟨(fun r : ℝ => r+d) ⁻¹' J, ho.preimage (continuous_id.add continuous_const), ?_, ?_, ?_,
      fun t => g (t+d), ?_, ?_, hg.comp_add d⟩
    · exact hc.preimage_mono (fun x y hxy => add_le_add_left hxy d)
    · change -(a.2+d)+d ∈ J
      rwa [show -(a.2+d)+d = -a.2 by ring]
    · change -(b.2+d)+d ∈ J
      rwa [show -(b.2+d)+d = -b.2 by ring]
    · change g (-(a.2+d)+d) = a.1
      rwa [show -(a.2+d)+d = -a.2 by ring]
    · change g (-(b.2+d)+d) = b.1
      rwa [show -(b.2+d)+d = -b.2 by ring]
  exact ⟨fun h => by simpa [add_assoc] using aux _ _ (-d) h, aux a b d⟩

lemma traj_zero (p : M) (t : ℝ) (q : M) : trajRel X (p,t) (q,0) ↔
    ∃ J : Set ℝ, IsOpen J ∧ OrdConnected J ∧ 0 ∈ J ∧ t ∈ J ∧
      ∃ g : ℝ → M, g 0 = p ∧ g t = q ∧ IsMIntegralCurveOn (I := 𝓘(ℝ,E)) g X J := by
  have he := traj_shift (X := X) (p,t) (q,0) (-t)
  simp only [add_neg_cancel,zero_add] at he
  rw [← he]
  simp only [trajRel, neg_zero, neg_neg]

variable [T2Space M] [IsManifold (𝓘(ℝ,E)) ∞ M]

lemma traj_equiv (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent 1 (fun p : M => (⟨p,X p⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    (h0 : ∀ p : M, (p,(0 : ℝ)) ∈ maximalFlowDomain (E := E) X) : Equivalence (trajRel X) := by
  constructor
  · intro a
    have h : trajRel X (a.1,0) (a.1,0) := by
      obtain ⟨J,ho,hc,hz,_,g,hg0,hg⟩ := h0 a.1
      exact ⟨J,ho,hc,by simpa using hz,by simpa using hz,g,by simpa using hg0,by simpa using hg0,hg⟩
    simpa using (traj_shift (X := X) (a.1,0) (a.1,0) a.2).2 h
  · rintro a b ⟨J,ho,hc,ha,hb,g,hga,hgb,hg⟩
    exact ⟨J,ho,hc,hb,ha,g,hgb,hga,hg⟩
  · rintro a b c ⟨J,hJ,hJc,ha,hb,g,hga,hgb,hg⟩ ⟨K,hK,hKc,hb',hc,k,hkb,hkc,hk⟩
    obtain ⟨l,hlg,hlk,hl⟩ := curve_paste hX hJ hK hJc hKc ⟨hb,hb'⟩ hg hk (hgb.trans hkb.symm)
    exact ⟨J ∪ K,hJ.union hK,(IsPreconnected.union _ hb hb' hJc.isPreconnected hKc.isPreconnected).ordConnected,
      Or.inl ha,Or.inr hc,l,(hlg ha).trans hga,(hlk hc).trans hkc,hl⟩

lemma relation_of_field [FiniteDimensional ℝ E]
    (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞ (fun p : M => (⟨p,X p⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    (h0 : ∀ p : M, (p,(0 : ℝ)) ∈ maximalFlowDomain (E := E) X) :
    hasSmoothTimeRelation (E := E) (maximalFlowDomain (E := E) X) := by
  classical
  let I := 𝓘(ℝ,E)
  have h1 : ContMDiff I I.tangent 1 (fun p : M => (⟨p,X p⟩ : TangentBundle I M)) := hX.of_le (by simp)
  let R : Setoid (M × ℝ) := ⟨trajRel X,traj_equiv h1 h0⟩
  have hz (p q : M) (h : R.r (p,0) (q,0)) : p = q := by
    obtain ⟨J,_,_,_,_,g,hg,hg',_⟩ := (traj_zero p 0 q).1 h
    exact hg.symm.trans hg'
  have hU (a : M × ℝ) : a ∈ maximalFlowDomain (E := E) X ↔ ∃ q : M, R.r a (q,0) := by
    rcases a with ⟨p,t⟩
    constructor
    · rintro ⟨J,ho,hc,hz,ht,g,hg,hgX⟩
      exact ⟨g t,(traj_zero p t (g t)).2 ⟨J,ho,hc,hz,ht,g,hg,rfl,hgX⟩⟩
    · rintro ⟨q,hq⟩
      obtain ⟨J,ho,hc,hz,ht,g,hg,_,hgX⟩ := (traj_zero p t q).1 hq
      exact ⟨J,ho,hc,hz,ht,g,hg,hgX⟩
  choose W g hWo hW0 hWs hWg using fun p => local_endpoints X hX p h0
  let f : M × ℝ → M := fun a => if h : ∃ q : M, R.r a (q,0) then h.choose else a.1
  have hg (p) (a) (ha : a ∈ W p) : R.r a (g p a,0) := (traj_zero a.1 a.2 _).2 (hWg p a ha)
  have hf (p) (a) (ha : a ∈ W p) : f a = g p a := by
    have hh : ∃ q : M, R.r a (q,0) := ⟨_,hg p a ha⟩
    rw [show f a = hh.choose by simp only [f,dif_pos hh]]
    exact hz _ _ (R.trans (R.symm hh.choose_spec) (hg p a ha))
  refine ⟨R, traj_shift, hz, hU, ⋃ p, W p, f, isOpen_iUnion hWo, fun p => mem_iUnion.2 ⟨p,hW0 p⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨p,hp⟩ := mem_iUnion.1 ha
    have hs := (hWs p a hp).contMDiffAt ((hWo p).mem_nhds hp)
    exact (hs.congr_of_eventuallyEq (Filter.mem_of_superset ((hWo p).mem_nhds hp) (fun b hb => hf p b hb))).contMDiffWithinAt
  · intro a ha
    obtain ⟨p,hp⟩ := mem_iUnion.1 ha
    rw [hf p a hp]
    exact hg p a hp

lemma uniform_complete
    (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent 1 (fun p : M => (⟨p,X p⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    {ε : ℝ} (hε : 0 < ε) (h : univ ×ˢ Ioo (-ε) ε ⊆ maximalFlowDomain (E := E) X) :
    maximalFlowDomain (E := E) X = univ := by
  have he : 0 < ε/2 := by linarith
  have hex (p : M) : ∃ γ, γ 0 = p ∧ IsMIntegralCurveOn (I := 𝓘(ℝ,E)) γ X (Ioo (-(ε/2)) (ε/2)) := by
    obtain ⟨J,ho,hc,hz,ht,g,hg,hgX⟩ := h (show (p,-(ε/2)) ∈ univ ×ˢ Ioo (-ε) ε from ⟨mem_univ _, by constructor <;> linarith⟩)
    obtain ⟨K,ho',hc',hz',ht',k,hk,hkX⟩ := h (show (p,ε/2) ∈ univ ×ˢ Ioo (-ε) ε from ⟨mem_univ _, by constructor <;> linarith⟩)
    obtain ⟨l,hl,_,hlX⟩ := curve_paste hX ho ho' hc hc' ⟨hz,hz'⟩ hgX hkX (hg.trans hk.symm)
    refine ⟨l,(hl hz).trans hg,hlX.mono ?_⟩
    intro t ht''
    rcases le_total t 0 with hh | hh
    · exact Or.inl (hc.out ht hz ⟨ht''.1.le,hh⟩)
    · exact Or.inr (hc'.out hz' ht' ⟨hh,ht''.2.le⟩)
  apply eq_univ_of_forall
  rintro ⟨p,t⟩
  obtain ⟨g,hg,hgX⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hX he hex p
  exact ⟨univ,isOpen_univ,ordConnected_univ,mem_univ _,mem_univ _,g,hg,hgX.isMIntegralCurveOn _⟩
end

lemma rel_translate {M : Type*} {R : Setoid (M × ℝ)}
    (hR : ∀ (a b : M × ℝ) (s : ℝ), R.r (a.1,a.2+s) (b.1,b.2+s) ↔ R.r a b)
    {p q : M} {s : ℝ} (hs : R.r (p,s) (q,0)) (t : ℝ) :
    R.r (p,t) (q,t-s) := by
  have h := (hR (p,s) (q,0) (t-s)).2 hs
  simpa [show s + (t-s) = t by ring] using h

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M]

lemma gen_smooth {W : Set (M × ℝ)} {f : M × ℝ → M} (ho : IsOpen W)
    (h0 : ∀ p : M, (p, (0 : ℝ)) ∈ W) (hf0 : ∀ p : M, f (p, 0) = p)
    (hf : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) (𝓘(ℝ,E)) ∞ f W) :
    ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞
      (fun p : M => (⟨p, mfderiv (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) (fun t => f (p,t)) 0 1⟩ : TangentBundle (𝓘(ℝ,E)) M)) := by
  let I := 𝓘(ℝ,E)
  let K := 𝓘(ℝ,ℝ)
  let k : M → TangentBundle (I.prod K) (M × ℝ) := fun p => ⟨(p,0), (0,1)⟩
  have hk : ContMDiff I (I.prod K).tangent ∞ k := by
    have hz : ContMDiff I I.tangent ∞ (Bundle.zeroSection E (fun p : M => TangentSpace I p)) := Bundle.contMDiff_zeroSection ℝ _
    exact contMDiff_equivTangentBundleProd_symm.comp (hz.prodMk (contMDiff_const (c := (⟨0,1⟩ : TangentBundle K ℝ))))
  have hu : UniqueMDiffOn (I.prod K) W := ho.uniqueMDiffOn
  have ht : ContMDiffOn (I.prod K).tangent I.tangent ∞ (tangentMapWithin (I.prod K) I f W)
      (Bundle.TotalSpace.proj ⁻¹' W) := hf.contMDiffOn_tangentMapWithin (by simp) hu
  have he (q : M) : tangentMapWithin (I.prod K) I f W (k q) =
      (⟨q, mfderiv K I (fun t => f (q,t)) 0 1⟩ : TangentBundle I M) := by
    let v : TangentBundle K ℝ := ⟨0,1⟩
    have hp : ContMDiffAt (I.prod K) I ∞ f (q,0) := (hf _ (h0 q)).contMDiffAt (ho.mem_nhds (h0 q))
    have hd := hp.mdifferentiableAt (by simp)
    rw [tangentMapWithin_eq_tangentMap (hu _ (h0 q)) hd]
    have hcomp : tangentMap K I (f ∘ fun t : ℝ => (q,t)) v =
        tangentMap (I.prod K) I f (tangentMap K (I.prod K) (fun t : ℝ => (q,t)) v) := by
      apply tangentMap_comp_at
      · exact hd
      · exact mdifferentiableAt_const.prodMk mdifferentiableAt_id
    rw [tangentMap_prod_right] at hcomp
    change (⟨f (q,0), mfderiv K I (fun t => f (q,t)) 0 1⟩ : TangentBundle I M) = _ at hcomp
    rw [hf0] at hcomp
    exact hcomp.symm
  exact contMDiffOn_univ.mp ((ht.comp hk.contMDiffOn (fun q _ => h0 q)).congr (fun q _ => (he q).symm))

lemma rel_curve {U : Set (M × ℝ)} (ho : IsOpen U)
    (h0 : ∀ p : M, (p, (0 : ℝ)) ∈ U) (hc : ∀ p : M, OrdConnected {t : ℝ | (p,t) ∈ U})
    (hr : hasSmoothTimeRelation (E := E) U) :
    ∃ X : (p : M) → TangentSpace (𝓘(ℝ,E)) p,
      ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓘(ℝ,E)) M)) ∧ maximalFlowDomain (E := E) X = U := by
  classical
  obtain ⟨R, hR, hz, hU, W, f, hw, hw0, hf, hfr⟩ := hr
  let I := 𝓘(ℝ,E)
  let K := 𝓘(ℝ,ℝ)
  have uniq {a : M × ℝ} {p q : M} (hp : R.r a (p,0)) (hq : R.r a (q,0)) : p = q :=
    hz p q (R.trans (R.symm hp) hq)
  have hf0 (p : M) : f (p,0) = p := uniq (hfr _ (hw0 p)) (R.refl _)
  let X : (p : M) → TangentSpace I p := fun p => mfderiv K I (fun t => f (p,t)) 0 1
  have hX : ContMDiff I I.tangent ∞ (fun p : M => (⟨p, X p⟩ : TangentBundle I M)) := gen_smooth hw hw0 hf0 hf
  let D (x : E) : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x
  have hD (q : M) : HasMFDerivAt K I (fun t => f (q,t)) 0 (D (X q)) := by
    have hs : ContMDiffAt (I.prod K) I ∞ f (q,0) := (hf _ (hw0 q)).contMDiffAt (hw.mem_nhds (hw0 q))
    have hd : MDifferentiableAt K I (fun t => f (q,t)) 0 :=
      (hs.mdifferentiableAt (by simp)).comp 0 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have he : D (X q) = mfderiv K I (fun t => f (q,t)) 0 := by
      apply ContinuousLinearMap.ext_ring
      change (1 : ℝ) • (X q : E) = X q
      exact one_smul ℝ (X q : E)
    exact (congrArg (fun L : ℝ →L[ℝ] E => HasMFDerivAt K I (fun t => f (q,t)) 0 L) he).mpr hd.hasMFDerivAt
  have near (q : M) (s : ℝ) : ∀ᶠ t in nhds s, (q,t-s) ∈ W := by
    have hct : Continuous (fun t : ℝ => (q,t-s)) := continuous_const.prodMk (continuous_id.sub continuous_const)
    exact hct.continuousAt.preimage_mem_nhds (by simpa using hw.mem_nhds (hw0 q))
  have htrans (s : ℝ) : HasMFDerivAt K K (fun t : ℝ => t-s) s (ContinuousLinearMap.id ℝ ℝ) := by
    have he : ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext_ring
      simp
    rw [← he]
    exact ((hasDerivAt_id s).sub_const s).hasFDerivAt.hasMFDerivAt
  have hsmoothLocal (p : M) (s : ℝ) : HasMFDerivAt K I (fun t => f (p,t-s)) s (D (X p)) := by
    have hd : HasMFDerivAt K I (fun t => f (p,t)) ((fun t : ℝ => t-s) s) (D (X p)) := by
      change HasMFDerivAt K I (fun t => f (p,t)) (s-s) (D (X p))
      rw [sub_self]
      exact hD p
    have he : D (X p) ∘SL ContinuousLinearMap.id ℝ ℝ = D (X p) := ContinuousLinearMap.comp_id _
    exact (congrArg (fun L : ℝ →L[ℝ] E => HasMFDerivAt K I (fun t => f (p,t-s)) s L) he).mp
      (hd.comp (f := fun t : ℝ => t-s) s (htrans s))
  refine ⟨X, hX, ?_⟩
  apply le_antisymm
  · rintro ⟨p,t⟩ ⟨J, hJo, hJc, hJ0, hJt, g, hg0, hg⟩
    have loc (s : ℝ) (hs : s ∈ J) : ∀ᶠ r in nhds s, R.r (g s,-s) (g r,-r) := by
      let k : ℝ → M := fun r => f (g s,r-s)
      have hk0 : k s = g s := by simp [k, hf0]
      have hkg : IsMIntegralCurveAt k X s := by
        filter_upwards [near (g s) s] with r hr
        have hrs : R.r (g s,r-s) (k r,0) := hfr _ hr
        have he : k =ᶠ[nhds r] (fun u => f (k r,u-r)) := by
          have hct : Continuous (fun u : ℝ => (g s,u-s)) := continuous_const.prodMk (continuous_id.sub continuous_const)
          have hh : ∀ᶠ u in nhds r, (g s,u-s) ∈ W := hct.continuousAt.preimage_mem_nhds (hw.mem_nhds hr)
          filter_upwards [hh, near (k r) r] with u hu hv
          have hr' := rel_translate hR hrs (u-s)
          rw [show u-s-(r-s) = u-r by ring] at hr'
          exact uniq (hfr _ hu) (R.trans hr' (hfr _ hv))
        exact (hsmoothLocal (k r) r).congr_of_eventuallyEq he
      have he := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
        ((hX.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) (g s)) (hg.isMIntegralCurveAt (hJo.mem_nhds hs)) hkg hk0.symm
      filter_upwards [he, near (g s) s] with r hr hu
      have hk := (hR (g s,r-s) (k r,0) (-r)).2 (hfr _ hu)
      simpa [← hr, show r-s + -r = -s by ring] using hk
    have hh : R.r (g 0,-(0 : ℝ)) (g t,-t) := hJc.isPreconnected.induction₂
      (fun r s => R.r (g r,-r) (g s,-s)) (fun r hr => (loc r hr).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ => R.trans) (fun _ _ _ _ => R.symm) hJ0 hJt
    have hrt := (hR (g 0,-(0 : ℝ)) (g t,-t) t).2 hh
    exact (hU _).2 ⟨g t, by simpa [hg0] using hrt⟩
  · rintro ⟨p,t⟩ ht
    let J : Set ℝ := {r | (p,r) ∈ U}
    let g : ℝ → M := fun s => if h : ∃ q : M, R.r (p,s) (q,0) then h.choose else p
    have hg (s : ℝ) (hs : s ∈ J) : R.r (p,s) (g s,0) := by
      have he := (hU (p,s)).1 hs
      simpa only [g, dif_pos he] using he.choose_spec
    have hj : IsOpen J := ho.preimage (continuous_const.prodMk continuous_id)
    refine ⟨J, hj, hc p, h0 p, ht, g, uniq (hg 0 (h0 p)) (R.refl _), ?_⟩
    intro s hs
    have he : g =ᶠ[nhds s] (fun r => f (g s,r-s)) := by
      filter_upwards [hj.mem_nhds hs, near (g s) s] with r hr hw'
      exact uniq (hg r hr) (R.trans (rel_translate hR (hg s hs) r) (hfr _ hw'))
    exact ((hsmoothLocal (g s) s).congr_of_eventuallyEq he).hasMFDerivWithinAt
end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_173567.main := by
  intros E _ _ _ M _ _ _ _ _ U _ ho h0 hc
  constructor
  · rintro ⟨hn,X,hX,rfl⟩
    refine ⟨?_, OMA.relation_of_field hX h0⟩
    rintro ⟨ε,hε,h⟩
    exact hn (OMA.uniform_complete (hX.of_le (by simp)) hε h)
  · rintro ⟨hn,hr⟩
    refine ⟨?_, OMA.rel_curve ho h0 hc hr⟩
    rintro rfl
    exact hn ⟨1,zero_lt_one,subset_univ _⟩
