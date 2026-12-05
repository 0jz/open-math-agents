import OMAStatements.S_mo_222417

open OMA.S_mo_222417 Set Metric Topology Filter MeasureTheory Polynomial Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator unitInterval
universe u
namespace OMA222
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem injSmall {L : E →L[ℝ] E} {t : ℝ} (h : |t| * ‖L‖ < 1) :
    Function.Injective ((1 + t • L : E →L[ℝ] E) : E → E) := by
  intro x y hxy
  have hh : x - y = -(t • L (x - y)) := by
    have hh' : x + t • L x = y + t • L y := hxy
    rw [map_sub, smul_sub]
    linear_combination (norm := module) hh'
  have hle : ‖x - y‖ ≤ (|t| * ‖L‖) * ‖x - y‖ := calc
    ‖x - y‖ = ‖-(t • L (x-y))‖ := congrArg norm hh
    _ = |t| * ‖L (x-y)‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (L.le_opNorm _) (abs_nonneg _)
  have hz : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

variable [FiniteDimensional ℝ E]

theorem detSmall {L : E →L[ℝ] E} {t : ℝ} (h0 : 0 ≤ t) (h : t * ‖L‖ < 1) :
    0 < (1 + t • L).det := by
  by_contra hn
  have hc : ContinuousOn (fun s : ℝ ↦ (1 + s • L).det) (Icc 0 t) :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.add
      (continuous_id.smul continuous_const))).continuousOn
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' h0 hc ⟨le_of_not_gt hn, by simp [ContinuousLinearMap.det]⟩
  have hi := injSmall (L := L) (t := s) (by
    rw [abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg L)).trans_lt h)
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he) (LinearMap.ker_eq_bot.mpr hi)

theorem detSingular {r : E → E} {x : E} {L : E →L[ℝ] E} (hr : HasFDerivAt r L x)
    (h : ∀ᶠ y in 𝓝 x, ‖r y‖ = 1) : L.det = 0 := by
  by_contra hn
  have hj : Function.Surjective L := LinearMap.injective_iff_surjective.1 <|
    LinearMap.ker_eq_bot.1 (not_not.mp (fun hbot ↦ hn (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hbot)))
  obtain ⟨v, hv⟩ := hj (r x)
  have hconst : HasFDerivAt (fun y ↦ ‖r y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h.mono fun y hy ↦ by simp [hy])
  have he := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ v) (hr.norm_sq.unique hconst)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at he
  rw [hv, real_inner_self_eq_norm_sq, h.self_of_nhds] at he
  norm_num at he

theorem evalDetPoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (t : ℝ) :
    eval t (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix n n ℝ).map C)) = (1 + t • M).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, coe_evalRingHom, eval_X, eval_C, eval_C, add_comm]

theorem detPoly (L : E →L[ℝ] E) : ∃ p : ℝ[X], p.natDegree ≤ Module.finrank ℝ E ∧
    ∀ t : ℝ, p.eval t = (1 + t • L).det := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (L : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin _) (Fin _) ℝ).map C), ?_, ?_⟩
  · simpa using natDegree_det_X_add_C_le M (1 : Matrix (Fin _) (Fin _) ℝ)
  · intro t
    have h : ((1 + t • L : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • (L : E →ₗ[ℝ] E) := by
      ext; simp
    have h' : LinearMap.toMatrix b b (t • (L : E →ₗ[ℝ] E)) = t • M := by simp [M]
    rw [evalDetPoly, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b,
      h, map_add, LinearMap.toMatrix_one b, h']

theorem integralPoly [MeasurableSpace E] (μ : Measure E) {L : E → E →L[ℝ] E}
    (hi : ∀ t : ℝ, Integrable (fun x ↦ (1 + t • L x).det) μ) :
    ∃ p : ℝ[X], ∀ t, p.eval t = ∫ x, (1 + t • L x).det ∂μ := by
  let T := Finset.range (Module.finrank ℝ E + 1)
  have hn : Set.InjOn (fun j : ℕ ↦ (j : ℝ)) (T : Set ℕ) := fun _ _ _ _ h ↦ Nat.cast_injective h
  refine ⟨Lagrange.interpolate T (fun j : ℕ ↦ (j : ℝ)) (fun j ↦ ∫ x, (1 + (j : ℝ) • L x).det ∂μ), ?_⟩
  intro t
  have hpt : ∀ x, (1 + t • L x).det = ∑ j ∈ T, (1 + (j : ℝ) • L x).det *
      (Lagrange.basis T (fun j : ℕ ↦ (j : ℝ)) j).eval t := by
    intro x
    obtain ⟨p, hp, he⟩ := detPoly (L x)
    have hd : p.degree < T.card := by
      apply (degree_le_of_natDegree_le hp).trans_lt
      rw [show T.card = Module.finrank ℝ E + 1 by simp [T]]
      exact_mod_cast Nat.lt_succ_self (Module.finrank ℝ E)
    rw [← he]
    conv_lhs => rw [Lagrange.eq_interpolate hn hd]
    simp [Lagrange.interpolate_apply, eval_finsetSum, he]
  simp_rw [hpt]
  have hInt (j : ℕ) (_ : j ∈ T) : Integrable (fun x => (1 + (j : ℝ) • L x).det *
      (Lagrange.basis T (fun k : ℕ ↦ (k : ℝ)) j).eval t) μ := (hi (j : ℝ)).mul_const _
  rw [MeasureTheory.integral_finsetSum _ hInt]
  simp [Lagrange.interpolate_apply, eval_finsetSum, MeasureTheory.integral_mul_const]

theorem smallVolume [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : E → E} {L : E → E →L[ℝ] E} {K t : ℝ}
    (hr : ∀ x ∈ closedBall (0 : E) 1, HasStrictFDerivAt (fun z => r z - z) (L x) x)
    (hK : ∀ x ∈ closedBall (0 : E) 1, ‖L x‖ ≤ K)
    (hrS : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hid : ∀ x, ‖x‖ = 1 → r x = x)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (htK : t * K < 1) :
    ∫ x in ball (0 : E) 1, (1 + t • L x).det ∂μ = μ.real (ball (0 : E) 1) := by
  let f := fun x : E => x + t • (r x - x)
  have hf x (hx : x ∈ closedBall (0 : E) 1) : HasStrictFDerivAt f (1 + t • L x) x :=
    (hasStrictFDerivAt_id x).add ((hr x hx).const_smul t)
  have hfc : ContinuousOn f (closedBall (0 : E) 1) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have htL x (hx : x ∈ closedBall (0 : E) 1) : t * ‖L x‖ < 1 :=
    (mul_le_mul_of_nonneg_left (hK x hx) ht0).trans_lt htK
  have hInj : InjOn f (closedBall (0 : E) 1) := by
    intro x hx y hy hxy
    have hl := (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hr z hz).hasFDerivAt.hasFDerivWithinAt) hK hx hy
    have he : x - y = t • ((r y - y) - (r x - x)) := by
      dsimp [f] at hxy
      rw [smul_sub]
      linear_combination (norm := module) hxy
    have hle : ‖x-y‖ ≤ t * K * ‖x-y‖ := calc
      ‖x-y‖ = t * ‖(r y-y) - (r x-x)‖ := by rw [he, norm_smul, Real.norm_of_nonneg ht0]
      _ ≤ t * (K * ‖y-x‖) := mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hl) ht0
      _ = _ := by rw [norm_sub_rev y x, mul_assoc]
    have hz : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hz)
  have hm : MapsTo f (ball (0 : E) 1) (ball (0 : E) 1) := by
    intro x hx
    have hn := mem_ball_zero_iff.1 hx
    have he : f x = (1-t) • x + t • r x := by dsimp [f]; module
    rw [he, mem_ball_zero_iff]
    calc
      ‖(1-t) • x + t • r x‖ ≤ (1-t) * ‖x‖ + t * 1 := by
        simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1.le),
          Real.norm_of_nonneg ht0, hrS x (ball_subset_closedBall hx)] using
          norm_add_le ((1-t) • x) (t • r x)
      _ < 1 := by nlinarith
  have hboundary x (hx : x ∈ closedBall (0 : E) 1) (hy : f x ∈ ball (0 : E) 1) : x ∈ ball (0 : E) 1 := by
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | he
    · exact mem_ball_zero_iff.2 hlt
    · simp [f, hid x he, he] at hy
  have himage : f '' ball (0 : E) 1 = ball (0 : E) 1 := by
    refine Subset.antisymm (image_subset_iff.2 hm) ?_
    have hop : IsOpen (f '' ball (0 : E) 1) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro y ⟨x, hx, rfl⟩
      have hx' := ball_subset_closedBall hx
      have hinj := injSmall (L := L x) (by rw [abs_of_nonneg ht0]; exact htL x hx')
      rw [← (hf x hx').map_nhds_eq_of_surj (LinearMap.range_eq_top.2
        (LinearMap.injective_iff_surjective.1 hinj))]
      exact image_mem_map (isOpen_ball.mem_nhds hx)
    have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
    refine (convex_ball (0 : E) 1).isPreconnected.subset_of_closure_inter_subset hop
      ⟨f 0, hm h0, 0, h0, rfl⟩ ?_
    rintro y ⟨hy, hyB⟩
    obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : E) 1).image_of_continuousOn hfc).isClosed hy
    exact ⟨x, hboundary x hx hyB, rfl⟩
  have he := integral_image_eq_integral_abs_det_fderiv_smul μ isOpen_ball.measurableSet
    (fun x hx ↦ (hf x (ball_subset_closedBall hx)).hasFDerivAt.hasFDerivWithinAt)
    (hInj.mono ball_subset_closedBall) (fun _ ↦ (1 : ℝ))
  rw [himage, setIntegral_const, smul_eq_mul, mul_one] at he
  rw [he]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ ?_
  rw [smul_eq_mul, mul_one, abs_of_pos (detSmall ht0 (htL x (ball_subset_closedBall hx)))]

theorem smoothRetImpossible (r : E → E) (hr : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r x)
    (hrS : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hid : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let D := fderiv ℝ r
  have hr' (x : E) (hx : x ∈ closedBall (0 : E) 1) : HasStrictFDerivAt r (D x) x :=
    (hr x hx).hasStrictFDerivAt one_ne_zero
  have hDc : ContinuousOn D (closedBall (0 : E) 1) := fun x hx ↦
    ((hr x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hLc : ContinuousOn (fun x ↦ D x - 1) (closedBall (0 : E) 1) := hDc.sub continuousOn_const
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hLc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_closedBall_self zero_le_one))
  have hi (t : ℝ) : Integrable (fun x ↦ (1 + t • (D x - 1)).det) (μ.restrict (ball (0 : E) 1)) :=
    (((ContinuousLinearMap.continuous_det.comp
      ((continuous_const_smul t).const_add 1)).comp_continuousOn hLc).integrableOn_compact
      (μ := μ) (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  obtain ⟨p, hp⟩ := integralPoly _ hi
  have hk t (ht : t ∈ Ico 0 (1 / (K+1))) : p.eval t = μ.real (ball (0 : E) 1) := by
    rw [hp]
    have ht' := (lt_div_iff₀ (by linarith : 0 < K+1)).1 ht.2
    exact smallVolume μ (fun x hx => (hr' x hx).sub (hasStrictFDerivAt_id x)) hK hrS hid
      ht.1 (by nlinarith [ht.1]) (by nlinarith [ht.1])
  have hp' : p = C (μ.real (ball (0 : E) 1)) := by
    apply sub_eq_zero.1
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ico_infinite (by positivity : (0 : ℝ) < 1 / (K+1))).mono ?_
    intro t ht
    simp [Polynomial.IsRoot, hk t ht]
  have h1 := hp 1
  rw [hp', eval_C] at h1
  have h0 : ∫ x in ball (0 : E) 1, (1 + (1 : ℝ) • (D x - 1)).det ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [one_smul, add_sub_cancel]
    apply detSingular (hr' x (ball_subset_closedBall hx)).hasFDerivAt
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hrS y (ball_subset_closedBall hy)
  have hpos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  linarith
end

noncomputable def normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E := ‖x‖⁻¹ • x

theorem normNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    ‖normalize x‖ = 1 := by
  rw [normalize, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem noRet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (r : C(↥(closedBall (0 : E) 1), E)) (hn : ∀ x, ‖r x‖ = 1)
    (hid : ∀ x, ‖x.val‖ = 1 → r x = x.val) : False := by
  let P : E → ↥(closedBall (0 : E) 1) := fun x => ⟨(max 1 ‖x‖)⁻¹ • x, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).2 (by simp)⟩
  have hc : Continuous P := by
    apply Continuous.subtype_mk
    exact (((continuous_const.max continuous_norm).inv₀ (fun x => by positivity))).smul continuous_id
  let f := fun x => r (P x)
  have hf : Continuous f := r.continuous.comp hc
  have hfn : ∀ x, ‖f x‖ = 1 := fun x => hn _
  have hne {x : E} (hx : 1 < ‖x‖) : x ≠ 0 := by intro hh; rw [hh, norm_zero] at hx; linarith
  have hfe (x : E) (hx : 1 < ‖x‖) : f x = normalize x := by
    have he : (P x).val = normalize x := by simp [P, normalize, max_eq_right hx.le]
    exact (hid _ (he ▸ normNormalize (hne hx))).trans he
  have hN (x : E) (hx : x ≠ 0) : ContDiffAt ℝ 1 normalize x :=
    ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
  have hk : ( {x : E | 1 < ‖x‖} : Set E) ∈ nhdsSet {x : E | 2 ≤ ‖x‖} := by
    apply (isOpen_lt continuous_const continuous_norm).mem_nhdsSet.mpr
    intro x hx
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hx
  have hs : ContDiffOn ℝ 1 f {x : E | 1 < ‖x‖} := by
    apply ContDiffOn.congr (f := normalize)
    · intro x hx
      exact (hN x (hne hx)).contDiffWithinAt
    · exact hfe
  obtain ⟨g, hg, hclose, heq, _⟩ := hf.exists_contDiff_approx_and_eqOn 1
    (ε := fun _ => (1 : ℝ)/2) continuous_const (fun _ => by norm_num)
    (isClosed_le continuous_const continuous_norm) hk hs
  have hgne x : g x ≠ 0 := by
    intro hh
    have h := hclose x
    rw [hh, dist_zero_left, hfn] at h
    norm_num at h
  let q := fun x : E => normalize (g ((2 : ℝ) • x))
  apply smoothRetImpossible q
  · intro x hx
    have h : ContDiffAt ℝ 1 (fun y : E => g ((2 : ℝ) • y)) x :=
      hg.contDiffAt.comp x (contDiffAt_id.const_smul (2 : ℝ))
    exact (hN _ (hgne ((2 : ℝ) • x))).comp x h
  · exact fun x _ => normNormalize (hgne ((2 : ℝ) • x))
  · intro x hx
    have htwo : ‖(2 : ℝ) • x‖ = 2 := by simp [norm_smul, hx]
    have h : g ((2 : ℝ) • x) = x := by
      rw [heq (show (2 : ℝ) • x ∈ {y : E | 2 ≤ ‖y‖} from htwo.ge), hfe _ (by rw [htwo]; norm_num),
        normalize, htwo, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    simp [q, h, normalize, hx]

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev J := ULift.{u} I
abbrev B := C(J.{u}, M)
noncomputable def endDiag : StarSubalgebra ℂ B.{u} where
  carrier := {f | ∀ t : I, t = 0 ∨ t = 1 → (f (ULift.up t)).IsDiag}
  zero_mem' := fun _ _ => Matrix.isDiag_zero
  one_mem' := fun _ _ => Matrix.isDiag_one
  add_mem' ha hb := fun t ht => (ha t ht).add (hb t ht)
  algebraMap_mem' c := by
    intro t ht
    simpa only [Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply] using
      (Matrix.isDiag_smul_one (Fin 2) c)
  mul_mem' {a b} ha hb := by
    intro t ht
    change (a (ULift.up t) * b (ULift.up t)).IsDiag
    rw [← (ha t ht).diagonal_diag, ← (hb t ht).diagonal_diag, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  star_mem' ha := fun t ht => (ha t ht).conjTranspose
instance : IsClosed (endDiag.{u} : Set B.{u}) := by
  have e : (endDiag.{u} : Set B.{u}) = ⋂ t : I, ⋂ _ : t = 0 ∨ t = 1, ⋂ i : Fin 2, ⋂ j : Fin 2,
      ⋂ _ : i ≠ j, {f : B.{u} | f (ULift.up t) i j = 0} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
abbrev A := ↥endDiag.{u}
noncomputable instance : CStarAlgebra A.{u} := StarSubalgebra.cstarAlgebra endDiag

noncomputable def evalA (t : I) : A.{u} →* M where
  toFun f := f.val (ULift.up t)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diag_at (f : A.{u}) (t : I) (ht : t = 0 ∨ t = 1) : (evalA t f).IsDiag := f.property t ht

theorem isunitA {f : A.{u}} (h : ∀ t : I, (evalA t f).det ≠ 0) : IsUnit f := by
  apply (StarSubalgebra.coe_isUnit endDiag).1
  apply (ContinuousMap.isUnit_iff_forall_isUnit _).2
  intro t
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (h t.down))

theorem det_ne (f : A.{u}ˣ) (t : I) : (evalA t (f : A.{u})).det ≠ 0 :=
  isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (f.isUnit.map (evalA t)))

noncomputable def unitsA {X : Type*} [TopologicalSpace X] (F : X × I → M) (hc : Continuous F)
    (hd : ∀ x t, t = 0 ∨ t = 1 → (F (x, t)).IsDiag) (hu : ∀ x t, (F (x, t)).det ≠ 0) : X → A.{u}ˣ :=
  fun x => (isunitA (f := ⟨⟨fun t => F (x, t.down), hc.comp (continuous_const.prodMk continuous_uliftDown)⟩, hd x⟩) (hu x)).unit

@[simp] theorem unitsA_apply {X : Type*} [TopologicalSpace X] (F : X × I → M) (hc : Continuous F)
    (hd : ∀ x t, t = 0 ∨ t = 1 → (F (x, t)).IsDiag) (hu : ∀ x t, (F (x, t)).det ≠ 0) (x : X) (t : I) :
    evalA t (unitsA F hc hd hu x : A.{u}) = F (x, t) := by
  unfold unitsA
  rw [IsUnit.unit_spec]
  rfl

theorem unitsA_cont {X : Type*} [TopologicalSpace X] (F : X × I → M) (hc : Continuous F)
    (hd : ∀ x t, t = 0 ∨ t = 1 → (F (x, t)).IsDiag) (hu : ∀ x t, (F (x, t)).det ≠ 0) :
    Continuous (unitsA F hc hd hu : X → A.{u}ˣ) := by
  apply (Units.isOpenEmbedding_val (R := A.{u})).isEmbedding.continuous_iff.2
  apply (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : A.{u} → B.{u})).continuous_iff.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hh : Continuous (fun p : X × J.{u} => F (p.1, p.2.down)) := hc.comp
    (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
  convert hh using 1
  funext p
  exact unitsA_apply.{u} F hc hd hu p.1 p.2.down

theorem extA {f g : A.{u}ˣ} (h : ∀ t, evalA t (f : A.{u}) = evalA t (g : A.{u})) : f = g :=
  Units.ext (Subtype.ext (ContinuousMap.ext (fun t => h t.down)))

theorem eval_cont : Continuous (fun p : A.{u}ˣ × I => evalA p.2 (p.1 : A.{u})) := by
  change Continuous (fun p : A.{u}ˣ × I => ((p.1 : A.{u}).val : B.{u}) (ULift.up p.2))
  fun_prop

theorem joinedA {F : I × I → M} (hc : Continuous F)
    (hd : ∀ x t, t = 0 ∨ t = 1 → (F (x, t)).IsDiag) (hu : ∀ x t, (F (x, t)).det ≠ 0)
    {f g : A.{u}ˣ} (hf : ∀ t, F (0,t) = evalA t (f : A.{u})) (hg : ∀ t, F (1,t) = evalA t (g : A.{u})) :
    Joined f g := by
  refine ⟨⟨⟨unitsA F hc hd hu, unitsA_cont F hc hd hu⟩, ?_, ?_⟩⟩
  · exact extA (fun t => (unitsA_apply.{u} F hc hd hu 0 t).trans (hf t))
  · exact extA (fun t => (unitsA_apply.{u} F hc hd hu 1 t).trans (hg t))

theorem continuous_mat {X : Type*} [TopologicalSpace X] {a b c d : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => !![a x, b x; c x, d x]) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  exacts [ha,hb,hc,hd]

noncomputable def cm (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
@[simp] theorem cm_re (x y : ℝ) : (cm x y).re = x := by simp [cm]
@[simp] theorem cm_im (x y : ℝ) : (cm x y).im = y := by simp [cm]

theorem cm_cont {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => cm (a x) (b x)) := by unfold cm; fun_prop

theorem finiteAvoid (s : Set ℝ) (hs : s.Finite) {ε : ℝ} (he : 0 < ε) : ∃ x ∈ Ioo (-ε) ε, x ∉ s := by
  by_contra! h
  exact (Set.Ioo_infinite (by linarith : -ε < ε)) (hs.subset h)

theorem closeNonzero (f : C(I, ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ g : C(I, ℂ), (∀ t, g t ≠ 0) ∧ ∀ t, ‖g t - f t‖ < ε := by
  let fR : C(I, ℝ) := ⟨fun t => (f t).re, Complex.continuous_re.comp f.continuous⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 fR (ε/4) (by positivity)
  obtain ⟨u, hu, hun⟩ := finiteAvoid {(p.eval 0)} (Set.finite_singleton _) (show 0 < ε/4 by positivity)
  let q := p - Polynomial.C u
  have hq : q ≠ 0 := by
    intro h
    have hh : p.eval 0 - u = 0 := by simpa [q] using congrArg (Polynomial.eval 0) h
    exact hun (Set.mem_singleton_iff.2 (sub_eq_zero.1 hh).symm)
  let T : Set I := {t | q.eval (t : ℝ) = 0}
  have ht : T.Finite := by
    change (Subtype.val ⁻¹' {x | q.IsRoot x} : Set I).Finite
    exact (Polynomial.finite_setOf_isRoot hq).preimage Subtype.val_injective.injOn
  obtain ⟨v, hv, hvn⟩ := finiteAvoid ((fun t : I => -(f t).im) '' T) (ht.image _)
    (show 0 < ε/4 by positivity)
  let g : C(I, ℂ) := ⟨fun t => cm (q.eval (t : ℝ)) ((f t).im + v), cm_cont (by fun_prop) (by fun_prop)⟩
  refine ⟨g, ?_, ?_⟩
  · intro t hh
    apply hvn
    refine ⟨t, ?_, ?_⟩
    · have h := congrArg Complex.re hh
      simpa [g,T] using h
    · have h := congrArg Complex.im hh
      simp [g] at h
      linarith
  · intro t
    have h₁ : |p.eval (t : ℝ) - (f t).re| < ε/4 := by
      simpa [fR, Real.norm_eq_abs] using lt_of_le_of_lt
        (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Icc 0 1) - fR) t) hp
    have h₂ : |u| < ε/4 := abs_lt.2 hu
    have h₃ : |v| < ε/4 := abs_lt.2 hv
    have hform : g t - f t = ((p.eval (t : ℝ) - (f t).re - u : ℝ) : ℂ) + (v : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [g, q] <;> ring
    rw [hform]
    calc
      _ ≤ ‖((p.eval (t : ℝ) - (f t).re - u : ℝ) : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |p.eval (t : ℝ) - (f t).re - u| + |v| := by
        simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
      _ ≤ |p.eval (t : ℝ) - (f t).re| + |u| + |v| := by linarith [abs_sub (p.eval (t : ℝ) - (f t).re) u]
      _ < ε := by linarith

theorem diagJoin (f : A.{u}ˣ) (hf : ∀ t, (evalA t (f : A.{u})).IsDiag) : Joined f 1 := by
  let R := fun t => evalA t (f : A.{u})
  have hR : Continuous R := eval_cont.{u}.comp (continuous_const.prodMk continuous_id)
  let F := fun p : I × I => R (unitInterval.symm p.1 * p.2)
  have hF : Continuous F := by unfold F; fun_prop
  let c : A.{u}ˣ := unitsA (fun _ : Unit × I => R 0) continuous_const (fun _ _ _ => hf 0)
    (fun _ _ => det_ne f 0) ()
  have hc t : evalA t (c : A.{u}) = R 0 := unitsA_apply.{u} ..
  have hfc : Joined f c := joinedA.{u} hF (fun p q _ => hf _) (fun p q => det_ne f _)
    (fun t => by simp [F, R]) (fun t => by simp [F, hc])
  refine hfc.trans ?_
  let d := Matrix.diag (R 0)
  have hd : Matrix.diagonal d = R 0 := (hf 0).diagonal_diag
  have hne i : d i ≠ 0 := by
    have h := det_ne f 0
    change (R 0).det ≠ 0 at h
    rw [← hd, Matrix.det_diagonal, Finset.prod_ne_zero_iff] at h
    exact h i (Finset.mem_univ _)
  let G := fun p : I × I => Matrix.diagonal (fun i => Complex.exp ((1 - ((p.1 : ℝ) : ℂ)) * Complex.log (d i)))
  apply joinedA.{u} (F := G)
  · apply continuous_matrix
    intro i j
    by_cases h : i = j
    · subst j
      simpa [G, Matrix.diagonal_apply_eq] using (by fun_prop :
        Continuous (fun p : I × I => Complex.exp ((1 - ((p.1 : ℝ) : ℂ)) * Complex.log (d i))))
    · simp [G, Matrix.diagonal_apply_ne _ h, continuous_const]
  · exact fun _ _ _ => Matrix.isDiag_diagonal _
  · intro s t
    simp only [G, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ => Complex.exp_ne_zero _
  · intro t
    simp [G, Complex.exp_log (hne _), hd, hc]
  · intro t
    simp [G, Matrix.diagonal_one]

theorem diag_of_zero {R : M} (hb : R 0 1 = 0) (hc : R 1 0 = 0) : R.IsDiag := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact hb | exact hc

theorem pivotJoin (f : A.{u}ˣ) (ha : ∀ t, evalA t (f : A.{u}) 0 0 ≠ 0) : Joined f 1 := by
  let R := fun t => evalA t (f : A.{u})
  have hR : Continuous R := eval_cont.{u}.comp (continuous_const.prodMk continuous_id)
  let F : I × I → M := fun p =>
    let v : ℂ := 1 - ((p.1 : ℝ) : ℂ)
    let r := R p.2
    !![r 0 0, v * r 0 1; v * r 1 0, (r.det + v ^ 2 * r 0 1 * r 1 0) / r 0 0]
  have hF : Continuous F := by
    apply continuous_mat
    · fun_prop
    · fun_prop
    · fun_prop
    · apply Continuous.div <;> first | fun_prop | exact fun p => ha p.2
  have hEnd s t (ht : t = 0 ∨ t = 1) : (F (s,t)).IsDiag := by
    have hd : (R t).IsDiag := diag_at (f : A.{u}) t ht
    have e₀ : R t 0 1 = 0 := hd (by decide)
    have e₁ : R t 1 0 = 0 := hd (by decide)
    exact diag_of_zero (by change _ * R t 0 1 = 0; rw [e₀, mul_zero])
      (by change _ * R t 1 0 = 0; rw [e₁, mul_zero])
  have hDet s t : (F (s,t)).det ≠ 0 := by
    have hne : R t 0 0 ≠ 0 := ha t
    have e : (F (s,t)).det = (R t).det := by
      rw [Matrix.det_fin_two]
      dsimp [F]
      field_simp [hne]
      ring
    rw [e]
    exact det_ne f t
  have hs t : F (0,t) = R t := by
    have hne : R t 0 0 ≠ 0 := ha t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
    rw [Matrix.det_fin_two]
    field_simp [hne]
    ring
  have hj : Joined f (unitsA.{u} F hF hEnd hDet 1) :=
    joinedA.{u} hF hEnd hDet hs (fun t => (unitsA_apply.{u} F hF hEnd hDet 1 t).symm)
  refine hj.trans (diagJoin _ ?_)
  intro t
  rw [unitsA_apply]
  exact diag_of_zero (by simp [F]) (by simp [F])

theorem allJoin (f : A.{u}ˣ) : Joined f 1 := by
  let R := fun t => evalA t (f : A.{u})
  have hR : Continuous R := eval_cont.{u}.comp (continuous_const.prodMk continuous_id)
  let a : C(I, ℂ) := ⟨fun t => R t 0 0, by fun_prop⟩
  obtain ⟨t₀, -, hmin⟩ := isCompact_univ.exists_isMinOn (f := fun t : I => ‖(R t).det‖)
    (Set.univ_nonempty) (by fun_prop)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun t : I => R t 1 1) (by fun_prop)
  let δ := ‖(R t₀).det‖
  have hδ : 0 < δ := norm_pos_iff.mpr (det_ne f t₀)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (0 : I) (mem_univ _))
  obtain ⟨b, hb, hclose⟩ := closeNonzero a (show 0 < δ / (K+1) by positivity)
  let F : I × I → M := fun p =>
    !![a p.2 + ((p.1 : ℝ) : ℂ) * (b p.2 - a p.2), R p.2 0 1; R p.2 1 0, R p.2 1 1]
  have hF : Continuous F := by apply continuous_mat <;> fun_prop
  have hEnd s t (ht : t = 0 ∨ t = 1) : (F (s,t)).IsDiag := by
    have hd := diag_at (f : A.{u}) t ht
    exact diag_of_zero (hd (by decide)) (hd (by decide))
  have hDet s t : (F (s,t)).det ≠ 0 := by
    have e : (F (s,t)).det = (R t).det + ((s : ℝ) : ℂ) * (b t - a t) * R t 1 1 := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      change (R t 0 0 + ((s : ℝ) : ℂ) * (b t - a t)) * R t 1 1 - R t 0 1 * R t 1 0 = _
      ring
    rw [e]
    intro hh
    have he : ((s : ℝ) : ℂ) * (b t - a t) * R t 1 1 = -(R t).det := eq_neg_of_add_eq_zero_right hh
    have h := congrArg norm he
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.property.1, norm_neg] at h
    have hle : (s : ℝ) * ‖b t - a t‖ * ‖R t 1 1‖ ≤ ‖b t - a t‖ * K := by
      calc
        _ ≤ (1 * ‖b t - a t‖) * K := by gcongr; exacts [s.property.2, hK t (mem_univ _)]
        _ = _ := by rw [one_mul]
    have hlt := (lt_div_iff₀ (show 0 < K+1 by positivity)).1 (hclose t)
    have hd : δ ≤ ‖(R t).det‖ := hmin (mem_univ t)
    nlinarith [norm_nonneg (b t - a t)]
  have hs t : F (0,t) = R t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, a]
  have hj : Joined f (unitsA.{u} F hF hEnd hDet 1) :=
    joinedA.{u} hF hEnd hDet hs (fun t => (unitsA_apply.{u} F hF hEnd hDet 1 t).symm)
  refine hj.trans (pivotJoin _ ?_)
  intro t
  rw [unitsA_apply]
  simpa [F] using hb t

theorem connectedA : ConnectedSpace A.{u}ˣ := by
  letI : PathConnectedSpace A.{u}ˣ := ⟨⟨1⟩, fun x y => (allJoin x).trans (allJoin y).symm⟩
  infer_instance

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Q := Quaternion ℝ
abbrev S3 := ↥(sphere (0 : Q) 1)
abbrev Ball := ↥(closedBall (0 : Q) 1)
instance : FiniteDimensional ℝ Q := Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.finiteDimensional

noncomputable def qm (a b c d : ℝ) : Q := ⟨a,b,c,d⟩

theorem qm_cont {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => qm (a x) (b x) (c x) (d x)) := by
  have ht : Continuous (fun x => (WithLp.toLp 2 ![a x,b x,c x,d x] : EuclideanSpace ℝ (Fin 4))) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    exacts [ha,hb,hc,hd]
  have e := Quaternion.linearIsometryEquivTuple.symm.continuous.comp ht
  simpa [Function.comp_def, qm] using e

theorem qNorm (q : Q) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

noncomputable def qmat (q : Q) : M :=
  let a := cm q.re q.imI
  let b := cm q.imJ q.imK
  !![a, -star b; b, star a]

noncomputable def readQ (m : M) : Q := qm (m 0 0).re (m 0 0).im (m 1 0).re (m 1 0).im

theorem qmat_cont : Continuous qmat := by
  unfold qmat
  refine continuous_mat (cm_cont Quaternion.continuous_re Quaternion.continuous_imI) ?_
    (cm_cont Quaternion.continuous_imJ Quaternion.continuous_imK) ?_
  · exact (cm_cont Quaternion.continuous_imJ Quaternion.continuous_imK).star.neg
  · exact (cm_cont Quaternion.continuous_re Quaternion.continuous_imI).star

theorem readQ_cont : Continuous readQ := by
  unfold readQ
  apply qm_cont <;> fun_prop

@[simp] theorem readQ_qmat (q : Q) : readQ (qmat q) = q := by
  apply Quaternion.ext <;> simp [readQ, qmat, qm]

theorem qmat_det (q : Q) : (qmat q).det = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
  rw [qNorm, Matrix.det_fin_two]
  let n : ℝ := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2
  change _ = (n : ℂ)
  apply Complex.ext
  · change _ = n
    simp [qmat, Complex.mul_re]
    dsimp [n]
    ring
  · change _ = 0
    simp [qmat, Complex.mul_im]
    ring

theorem readQ_ne {m : M} (h : m.det ≠ 0) : readQ m ≠ 0 := by
  intro hn
  have h₀ : m 0 0 = 0 := by
    apply Complex.ext
    · exact congrArg (fun q : Q => q.re) hn
    · exact congrArg (fun q : Q => q.imI) hn
  have h₁ : m 1 0 = 0 := by
    apply Complex.ext
    · exact congrArg (fun q : Q => q.imJ) hn
    · exact congrArg (fun q : Q => q.imK) hn
  apply h
  simp [Matrix.det_fin_two, h₀, h₁]

theorem readQ_diag {m : M} (hd : m.IsDiag) : readQ m = (m 0 0 : Q) := by
  have h : m 1 0 = 0 := hd (by decide)
  apply Quaternion.ext <;> dsimp [readQ, qm] <;> simp [h]

theorem negOneQ : (-1 : Q) = qm (-1) 0 0 0 := by
  change qm (-(1:ℝ)) (-0) (-0) (-0) = _
  simp only [neg_zero]

theorem qmat_one : qmat 1 = 1 := by
  have h : (1 : Q) = qm 1 0 0 0 := rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [qmat, cm, qm, Matrix.one_apply]

theorem qmat_neg_one : qmat (-1) = -1 := by
  rw [negOneQ]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [qmat, cm, qm, Matrix.one_apply]

noncomputable def sPoint : S2 := ⟨EuclideanSpace.single (0 : Fin 3) 1, by
  rw [mem_sphere_zero_iff_norm]; simp⟩

noncomputable def z (t : I) : ℝ := 2 * (t : ℝ) - 1
noncomputable def w (t : I) : ℝ := Real.sqrt (1 - z t ^ 2)

theorem wSq (t : I) : w t ^ 2 = 1 - z t ^ 2 := by
  apply Real.sq_sqrt
  have h₀ : -1 ≤ z t := by unfold z; linarith [t.property.1]
  have h₁ : z t ≤ 1 := by unfold z; linarith [t.property.2]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1 + z t by linarith)]

theorem coordsNorm (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

noncomputable def lat (p : S2 × I) : S3 := ⟨qm (z p.2) (w p.2 * p.1.val 0)
    (w p.2 * p.1.val 1) (w p.2 * p.1.val 2), by
  apply mem_sphere_zero_iff_norm.2
  have h := (mem_sphere_zero_iff_norm.1 p.1.property)
  have h' := coordsNorm p.1.val
  rw [h] at h'
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [qNorm]
  change z p.2 ^ 2 + (w p.2 * p.1.val 0)^2 + (w p.2 * p.1.val 1)^2 + (w p.2 * p.1.val 2)^2 = 1 ^ 2
  rw [show z p.2 ^ 2 + (w p.2 * p.1.val 0)^2 + (w p.2 * p.1.val 1)^2 +
      (w p.2 * p.1.val 2)^2 = z p.2 ^ 2 + w p.2 ^ 2 * (p.1.val 0 ^ 2 + p.1.val 1 ^ 2 + p.1.val 2 ^ 2) by ring,
    ← h', wSq]
  ring⟩

theorem latContinuous : Continuous lat := by
  unfold lat
  apply Continuous.subtype_mk
  apply qm_cont <;> simp only [w, z] <;> fun_prop

theorem latEndpoint (x : S2) : (lat (x,0)).val = -1 ∧ (lat (x,1)).val = 1 := by
  constructor
  · rw [negOneQ]
    change qm _ _ _ _ = qm (-1) 0 0 0
    congr 1 <;> norm_num [z, w]
  · change qm _ _ _ _ = qm 1 0 0 0
    congr 1 <;> norm_num [z, w]

theorem latSurj : Function.Surjective lat := by
  intro q
  have hq := qNorm q.val
  rw [mem_sphere_zero_iff_norm.1 q.property] at hq
  have hB : -1 ≤ q.val.re ∧ q.val.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg q.val.imI, sq_nonneg q.val.imJ, sq_nonneg q.val.imK]
  let t : I := ⟨(q.val.re + 1)/2, by constructor <;> linarith [hB.1, hB.2]⟩
  have ht : z t = q.val.re := by unfold z t; dsimp; ring
  by_cases h : w t = 0
  · have hh := wSq t
    rw [h, ht] at hh
    have hi : q.val.imI = 0 ∧ q.val.imJ = 0 ∧ q.val.imK = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg q.val.imI, sq_nonneg q.val.imJ, sq_nonneg q.val.imK]
    refine ⟨(sPoint,t), Subtype.ext ?_⟩
    apply Quaternion.ext <;> simp [lat, qm, ht, h, hi.1, hi.2.1, hi.2.2]
  · let y : E3 := WithLp.toLp 2 ![q.val.imI, q.val.imJ, q.val.imK]
    have hnorm : ‖y‖ ^ 2 = w t ^ 2 := by
      rw [coordsNorm, wSq, ht]
      change q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 = _
      linarith
    have hw0 : 0 ≤ w t := Real.sqrt_nonneg _
    have hw : ‖y‖ = w t := (sq_eq_sq₀ (norm_nonneg y) hw0).mp hnorm
    let x : S2 := ⟨(w t)⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0), hw,
        inv_mul_cancel₀ h]⟩
    have he (i : Fin 3) : w t * x.val i = y i := by
      change w t * ((w t)⁻¹ * y i) = y i
      rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
    refine ⟨(x,t), Subtype.ext ?_⟩
    apply Quaternion.ext <;> simp [lat, qm, ht, he, y]

theorem fiberLat {p q : S2 × I} (h : lat p = lat q) : p = q ∨ (p.2 = q.2 ∧ (p.2 = 0 ∨ p.2 = 1)) := by
  have hz : z p.2 = z q.2 := congrArg (fun v : S3 => v.val.re) h
  have ht : p.2 = q.2 := by
    apply Subtype.ext
    unfold z at hz
    linarith
  by_cases h0 : p.2 = 0 ∨ p.2 = 1
  · exact Or.inr ⟨ht,h0⟩
  · have hw : w p.2 ≠ 0 := by
      intro hn
      have hs := wSq p.2
      rw [hn] at hs
      have hz' : z p.2 = -1 ∨ z p.2 = 1 := by
        have hm : (z p.2 + 1) * (z p.2 - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hm with hm | hm
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      apply h0
      rcases hz' with hz' | hz' <;> unfold z at hz'
      · left; apply Subtype.ext; change (p.2 : ℝ) = 0; linarith
      · right; apply Subtype.ext; change (p.2 : ℝ) = 1; linarith
    left
    apply Prod.ext _ ht
    apply Subtype.ext
    ext i
    apply mul_left_cancel₀ hw
    have hi : w p.2 * p.1.val i = w q.2 * q.1.val i := by
      fin_cases i
      · exact congrArg (fun v : S3 => v.val.imI) h
      · exact congrArg (fun v : S3 => v.val.imJ) h
      · exact congrArg (fun v : S3 => v.val.imK) h
    simpa only [ht] using hi

theorem normCQ (a : ℂ) : ‖(a : Q)‖ = ‖a‖ := by
  have h : ‖(a : Q)‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [qNorm, Complex.sq_norm, Complex.normSq_apply]
    simp [Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
      Quaternion.imK_coeComplex, pow_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

noncomputable def circleQ (q : Q) (h : ‖q‖ = 1) (hJ : q.imJ = 0) (hK : q.imK = 0) : Circle :=
  ⟨cm q.re q.imI, mem_sphere_zero_iff_norm.2 (by
    have hh := qNorm q
    rw [h, hJ, hK] at hh
    have hc := Complex.sq_norm (cm q.re q.imI)
    rw [Complex.normSq_apply, cm_re, cm_im] at hc
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    nlinarith)⟩

@[simp] theorem coe_circleQ (q : Q) (h : ‖q‖ = 1) (hJ : q.imJ = 0) (hK : q.imK = 0) :
    (((circleQ q h hJ hK : Circle) : ℂ) : Q) = q := by
  apply Quaternion.ext <;> simp [circleQ, hJ, hK]

noncomputable def phaseQ (r : ℝ) : Q := ((Circle.exp r : ℂ) : Q)

theorem phase_cont : Continuous phaseQ := by
  have hc : Continuous (fun a : ℂ => (a : Q)) := by
    apply continuous_iff_continuousAt.2
    intro a
    refine Metric.continuousAt_iff.2 ?_
    intro ε he
    refine ⟨ε, he, fun b hb => ?_⟩
    rw [dist_eq_norm]
    change ‖Quaternion.ofComplex b - Quaternion.ofComplex a‖ < ε
    rw [← map_sub]
    change ‖((b-a : ℂ) : Q)‖ < ε
    rwa [normCQ, ← dist_eq_norm]
  exact hc.comp (continuous_subtype_val.comp Circle.exp.continuous)

@[simp] theorem norm_phaseQ (r : ℝ) : ‖phaseQ r‖ = 1 := by simp [phaseQ, normCQ]
@[simp] theorem phase_zero : phaseQ 0 = 1 := by simp [phaseQ]

theorem phase_add (u v : ℝ) : phaseQ (u+v) = phaseQ u * phaseQ v := by
  simp [phaseQ, Circle.exp_add, Quaternion.coeComplex_mul]

theorem phase_cancel (u : ℝ) : phaseQ (-u) * phaseQ u = 1 := by
  rw [← phase_add, neg_add_cancel, phase_zero]

theorem S2_pre : PreconnectedSpace S2 := by
  apply isPreconnected_iff_preconnectedSpace.1
  apply isPreconnected_sphere
  rw [← Module.finrank_eq_rank]
  norm_num [finrank_euclideanSpace]

theorem liftPhase (F : C(I × S2, Circle)) (h₀ : ∀ x, F (0,x) = 1) (h₁ : ∀ x y, F (1,x) = F (1,y)) :
    ∃ L : C(I × S2, ℝ), (∀ x, L (0,x) = 0) ∧ (∀ x y, L (1,x) = L (1,y)) ∧
      ∀ p, Circle.exp (L p) = F p := by
  letI := S2_pre
  let f : C(S2, ℝ) := ContinuousMap.const _ 0
  have hz (x : S2) : F (0,x) = Circle.exp (f x) := by simp [f, h₀]
  let L := Circle.isCoveringMap_exp.liftHomotopy F f hz
  have he (p : I × S2) : Circle.exp (L p) = F p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f hz) p
  refine ⟨L, Circle.isCoveringMap_exp.liftHomotopy_zero F f hz, ?_, he⟩
  exact Circle.isCoveringMap_exp.const_of_comp (L.continuous.comp (continuous_const.prodMk continuous_id))
    (fun a b => by rw [he, he, h₁ a b])

theorem fixEnds (H : C(I × (S2 × I), Q)) (hn : ∀ p, ‖H p‖ = 1)
    (hEnds : ∀ s x t, t = 0 ∨ t = 1 → (H (s,x,t)).imJ = 0 ∧ (H (s,x,t)).imK = 0)
    (h₀₀ : ∀ x, H (0,x,0) = -1) (h₀₁ : ∀ x, H (0,x,1) = 1)
    (h₁ : ∀ x y t, H (1,x,t) = H (1,y,t)) :
    ∃ K : C(I × (S2 × I), Q), (∀ p, ‖K p‖ = 1) ∧
      (∀ x t, K (0,x,t) = H (0,x,t)) ∧ (∀ x y t, K (1,x,t) = K (1,y,t)) ∧
      (∀ s x, K (s,x,0) = -1) ∧ (∀ s x, K (s,x,1) = 1) := by
  let u₀ : I × S2 → Q := fun p => -H (p.1,p.2,0)
  let u₁ : I × S2 → Q := fun p => H (p.1,p.2,1)
  have hc₀ : Continuous u₀ := by unfold u₀; fun_prop
  have hc₁ : Continuous u₁ := by unfold u₁; fun_prop
  have hN₀ p : ‖u₀ p‖ = 1 := by simp [u₀, hn]
  have hJ₀ (p : I × S2) : (u₀ p).imJ = 0 := by simp [u₀, (hEnds p.1 p.2 0 (Or.inl rfl)).1]
  have hK₀ (p : I × S2) : (u₀ p).imK = 0 := by simp [u₀, (hEnds p.1 p.2 0 (Or.inl rfl)).2]
  have hN₁ p : ‖u₁ p‖ = 1 := hn _
  have hJ₁ (p : I × S2) : (u₁ p).imJ = 0 := (hEnds p.1 p.2 1 (Or.inr rfl)).1
  have hK₁ (p : I × S2) : (u₁ p).imK = 0 := (hEnds p.1 p.2 1 (Or.inr rfl)).2
  let E₀ : C(I × S2, Circle) := ⟨fun p => circleQ (u₀ p) (hN₀ p) (hJ₀ p) (hK₀ p), by
    apply Continuous.subtype_mk
    exact cm_cont (Quaternion.continuous_re.comp hc₀) (Quaternion.continuous_imI.comp hc₀)⟩
  let E₁ : C(I × S2, Circle) := ⟨fun p => circleQ (u₁ p) (hN₁ p) (hJ₁ p) (hK₁ p), by
    apply Continuous.subtype_mk
    exact cm_cont (Quaternion.continuous_re.comp hc₁) (Quaternion.continuous_imI.comp hc₁)⟩
  let valQ : Circle → Q := fun a => ((a : ℂ) : Q)
  have hC₀ (p : I × S2) : valQ (E₀ p) = u₀ p := coe_circleQ _ (hN₀ p) (hJ₀ p) (hK₀ p)
  have hC₁ (p : I × S2) : valQ (E₁ p) = u₁ p := coe_circleQ _ (hN₁ p) (hJ₁ p) (hK₁ p)
  have hOne : valQ 1 = 1 := by simp [valQ]
  have hInj : Function.Injective valQ := by
    intro a b h
    apply Subtype.ext
    apply Complex.ext
    · exact congrArg (fun q : Q => q.re) h
    · exact congrArg (fun q : Q => q.imI) h
  obtain ⟨L₀, hL₀, hL₀', he₀⟩ := liftPhase E₀
    (fun x => hInj (by rw [hC₀, hOne]; simp [u₀,h₀₀]))
    (fun x y => hInj (by rw [hC₀, hC₀]; simp only [u₀,h₁ x y 0]))
  obtain ⟨L₁, hL₁, hL₁', he₁⟩ := liftPhase E₁
    (fun x => hInj (by rw [hC₁, hOne]; simp [u₁,h₀₁]))
    (fun x y => hInj (by rw [hC₁,hC₁]; exact h₁ x y 1))
  let l := fun p : I × (S2 × I) => (1 - (p.2.2 : ℝ)) * L₀ (p.1,p.2.1) + (p.2.2 : ℝ) * L₁ (p.1,p.2.1)
  have hl : Continuous l := by unfold l; fun_prop
  let K : C(I × (S2 × I), Q) := ⟨fun p => phaseQ (-l p) * H p,
    (phase_cont.comp hl.neg).mul H.continuous⟩
  have hP₀ (s : I) (x : S2) : phaseQ (L₀ (s,x)) = -H (s,x,0) := by
    change valQ (Circle.exp (L₀ (s,x))) = _
    rw [he₀, hC₀]
  have hP₁ (s : I) (x : S2) : phaseQ (L₁ (s,x)) = H (s,x,1) := by
    change valQ (Circle.exp (L₁ (s,x))) = _
    rw [he₁, hC₁]
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    change ‖phaseQ (-l p) * H p‖ = 1
    rw [norm_mul, norm_phaseQ, hn, one_mul]
  · intro x t
    change phaseQ (-l (0,x,t)) * H (0,x,t) = H (0,x,t)
    simp [l, hL₀, hL₁]
  · intro x y t
    change phaseQ (-l (1,x,t)) * H (1,x,t) = phaseQ (-l (1,y,t)) * H (1,y,t)
    rw [h₁ x y t]
    simp only [l, hL₀' x y, hL₁' x y]
  · intro s x
    change phaseQ (-l (s,x,0)) * H (s,x,0) = -1
    have h : l (s,x,0) = L₀ (s,x) := by simp [l]
    have hh := congrArg Neg.neg (hP₀ s x)
    rw [neg_neg] at hh
    rw [h, ← hh, mul_neg, phase_cancel]
  · intro s x
    change phaseQ (-l (s,x,1)) * H (s,x,1) = 1
    have h : l (s,x,1) = L₁ (s,x) := by simp [l]
    rw [h, ← hP₁, phase_cancel]

noncomputable def tCoord (q : Ball) : I := ⟨(q.val.re + 1)/2, by
  have h := mem_closedBall_zero_iff.1 q.property
  have hh := qNorm q.val
  rcases le_or_gt (q.val.re) 1 with he | he
  · constructor
    · by_contra! hneg
      nlinarith [sq_nonneg q.val.imI, sq_nonneg q.val.imJ, sq_nonneg q.val.imK, norm_nonneg q.val]
    · linarith
  · exfalso
    nlinarith [sq_nonneg q.val.imI, sq_nonneg q.val.imJ, sq_nonneg q.val.imK, norm_nonneg q.val]⟩

theorem tCoord_cont : Continuous tCoord := by
  unfold tCoord
  apply Continuous.subtype_mk
  have h := Quaternion.continuous_re.comp (continuous_subtype_val (p := fun q : Q => q ∈ closedBall (0 : Q) 1))
  fun_prop

theorem retract_of_lat (K : C(I × (S2 × I), Q)) (hn : ∀ p, ‖K p‖ = 1)
    (h₀ : ∀ x t, K (0,x,t) = (lat (x,t)).val) (h₁ : ∀ x y t, K (1,x,t) = K (1,y,t))
    (he₀ : ∀ s x, K (s,x,0) = -1) (he₁ : ∀ s x, K (s,x,1) = 1) :
    ∃ r : C(Ball, Q), (∀ x, ‖r x‖ = 1) ∧ ∀ x, ‖x.val‖ = 1 → r x = x.val := by
  let cone : I × (S2 × I) → Ball := fun p => ⟨(1 - (p.1 : ℝ)) • (lat p.2).val, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2),
      mem_sphere_zero_iff_norm.1 (lat p.2).property, mul_one]
    linarith [p.1.property.1]⟩
  have hcone : Continuous cone := by
    unfold cone
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst))).smul
      (continuous_subtype_val.comp (latContinuous.comp continuous_snd))
  have hnorm (p : I × (S2 × I)) : ‖(cone p).val‖ = 1 - (p.1 : ℝ) := by
    change ‖(1 - (p.1 : ℝ)) • (lat p.2).val‖ = _
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2),
      mem_sphere_zero_iff_norm.1 (lat p.2).property, mul_one]
  have hsurj : Function.Surjective cone := by
    intro q
    have hq := mem_closedBall_zero_iff.1 q.property
    let s : I := ⟨1-‖q.val‖, ⟨by linarith, by linarith [norm_nonneg q.val]⟩⟩
    by_cases hz : q.val = 0
    · refine ⟨(1,sPoint,0), Subtype.ext ?_⟩
      simp [cone, hz]
    let y : S3 := ⟨normalize q.val, mem_sphere_zero_iff_norm.2 (normNormalize hz)⟩
    obtain ⟨p,hp⟩ := latSurj y
    refine ⟨(s,p), Subtype.ext ?_⟩
    change (1 - (s : ℝ)) • (lat p).val = _
    rw [hp]
    change (1 - (1 - ‖q.val‖)) • (‖q.val‖⁻¹ • q.val) = q.val
    rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
  let k : I → Q := fun t => K (1,sPoint,t)
  have hk : Continuous k := by unfold k; fun_prop
  have hkn t : ‖k t‖ = 1 := hn _
  have hknz t : k t ≠ 0 := by intro hh; have h := hkn t; rw [hh,norm_zero] at h; norm_num at h
  let G := fun p : I × (S2 × I) => K p / k p.2.2
  have hG : Continuous G := K.continuous.div (hk.comp (continuous_snd.comp continuous_snd)) (fun p => hknz p.2.2)
  have eqFib {p q} (h : cone p = cone q) : G p = G q := by
    have hs : p.1 = q.1 := by
      apply Subtype.ext
      have he := congrArg (fun a : Ball => ‖a.val‖) h
      simp only [hnorm] at he
      linarith
    by_cases hzero : p.1 = 1
    · have hq : q.1 = 1 := hs.symm.trans hzero
      rcases p with ⟨s,x,t⟩
      rcases q with ⟨u,y,v⟩
      dsimp at hzero hq
      subst s
      subst u
      change K (1,x,t) / k t = K (1,y,v) / k v
      have ht : K (1,x,t) = k t := h₁ x sPoint t
      have hv : K (1,y,v) = k v := h₁ y sPoint v
      rw [ht, hv, div_self (hknz t), div_self (hknz v)]
    have hp : 1 - (p.1 : ℝ) ≠ 0 := by
      intro hh
      apply hzero
      apply Subtype.ext
      change (p.1 : ℝ) = 1
      linarith
    have hl : lat p.2 = lat q.2 := by
      apply Subtype.ext
      have he := congrArg Subtype.val h
      change (1 - (p.1 : ℝ)) • (lat p.2).val = (1 - (q.1 : ℝ)) • (lat q.2).val at he
      rw [← hs] at he
      exact (smul_right_injective Q hp) he
    rcases fiberLat hl with he | ⟨he, he'⟩
    · exact congrArg G (Prod.ext hs he)
    · rcases p with ⟨s,x,t⟩
      rcases q with ⟨u,y,v⟩
      dsimp at hs he he'
      subst u
      subst v
      rcases he' with rfl | rfl
      · simp [G, he₀]
      · simp [G, he₁]
  let g := fun y : Ball => G (Classical.choose (hsurj y))
  have hg p : g (cone p) = G p := eqFib (Classical.choose_spec (hsurj (cone p)))
  have hquot : IsQuotientMap cone := by
    apply IsClosedMap.isQuotientMap _ hcone hsurj
    intro s hs
    exact (hs.isCompact.image hcone).isClosed
  have hgc : Continuous g := by
    apply hquot.continuous_iff.2
    convert hG using 1
    funext p
    exact hg p
  refine ⟨⟨fun y => g y * k (tCoord y), hgc.mul (hk.comp tCoord_cont)⟩, ?_, ?_⟩
  · intro y
    obtain ⟨p,rfl⟩ := hsurj y
    change ‖g (cone p) * k (tCoord (cone p))‖ = 1
    rw [hg, norm_mul, hkn, mul_one]
    simp [G, norm_div, hn, hkn]
  · intro y hy
    obtain ⟨⟨s,x,t⟩,rfl⟩ := hsurj y
    rw [hnorm] at hy
    have hs : s = 0 := by apply Subtype.ext; change (s : ℝ) = 0; dsimp at hy; linarith
    subst s
    have ht : tCoord (cone (0,x,t)) = t := by
      apply Subtype.ext
      change (((1 - (0 : ℝ)) • (lat (x,t)).val).re + 1) / 2 = (t : ℝ)
      rw [sub_zero, one_smul]
      change (z t + 1) / 2 = _
      unfold z
      ring
    change g (cone (0,x,t)) * k (tCoord (cone (0,x,t))) = (cone (0,x,t)).val
    rw [ht, hg]
    change (K (0,x,t) / k t) * k t = _
    rw [div_mul_cancel₀ _ (hknz t), h₀]
    simp [cone]

theorem normalize_cont {X : Type*} [TopologicalSpace X] {f : X → Q} (hf : Continuous f)
    (hne : ∀ x, f x ≠ 0) : Continuous (fun x => normalize (f x)) := by
  have hc : Continuous (fun x => ‖f x‖⁻¹) := hf.norm.inv₀ (fun x => norm_ne_zero_iff.2 (hne x))
  exact hc.smul hf

theorem imZero (a : ℂ) : (normalize (a : Q)).imJ = 0 ∧ (normalize (a : Q)).imK = 0 := by
  let d : ℝ := ‖(a : Q)‖⁻¹
  have h : normalize (a : Q) = ((((d : ℂ) * a : ℂ)) : Q) := by
    show d • (a : Q) = _
    rw [Algebra.smul_def, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]
    rfl
  rw [h]
  exact ⟨Quaternion.imJ_coeComplex _, Quaternion.imK_coeComplex _⟩

theorem obstruction
    (h : ∀ (s : S2) (f : C(S2, A.{u}ˣ)), f s = 1 → f.HomotopicRel (ContinuousMap.const S2 1) {s}) : False := by
  let F : S2 × I → M := fun p => qmat (lat p).val
  have hF : Continuous F := qmat_cont.comp (continuous_subtype_val.comp latContinuous)
  have hEnd x t (ht : t = 0 ∨ t = 1) : (F (x,t)).IsDiag := by
    rcases ht with rfl | rfl
    · rw [show F (x,0) = -1 by dsimp only [F]; rw [(latEndpoint x).1, qmat_neg_one]]
      exact Matrix.isDiag_one.neg
    · rw [show F (x,1) = 1 by dsimp only [F]; rw [(latEndpoint x).2, qmat_one]]
      exact Matrix.isDiag_one
  have hDet x t : (F (x,t)).det ≠ 0 := by
    dsimp only [F]
    rw [qmat_det, mem_sphere_zero_iff_norm.1 (lat (x,t)).property]
    norm_num
  let U : S2 → A.{u}ˣ := unitsA F hF hEnd hDet
  have hU : Continuous U := unitsA_cont.{u} F hF hEnd hDet
  let f : C(S2, A.{u}ˣ) := ⟨fun x => U x * (U sPoint)⁻¹, hU.mul continuous_const⟩
  have hf : f sPoint = 1 := by change U sPoint * (U sPoint)⁻¹ = 1; simp
  obtain ⟨T⟩ := h sPoint f hf
  let V : I × S2 → A.{u}ˣ := fun p => T p * U sPoint
  have hV : Continuous V := T.continuous.mul continuous_const
  have hV0 x : V (0,x) = U x := by
    dsimp only [V]
    rw [T.apply_zero]
    change U x * (U sPoint)⁻¹ * U sPoint = U x
    simp
  have hV1 x : V (1,x) = U sPoint := by simp [V, T.apply_one]
  let W := fun p : I × (S2 × I) => evalA p.2.2 (V (p.1,p.2.1) : A.{u})
  have hW : Continuous W := eval_cont.{u}.comp (show Continuous
    (fun p : I × (S2 × I) => (V (p.1,p.2.1),p.2.2)) from by fun_prop)
  have hne (p : I × (S2 × I)) : readQ (W p) ≠ 0 := readQ_ne (det_ne.{u} (V (p.1,p.2.1)) p.2.2)
  let H : C(I × (S2 × I), Q) := ⟨fun p => normalize (readQ (W p)),
    normalize_cont (readQ_cont.comp hW) hne⟩
  have hn p : ‖H p‖ = 1 := normNormalize (hne p)
  have h₀ x t : H (0,x,t) = (lat (x,t)).val := by
    change normalize (readQ (evalA t (V (0,x) : A.{u}))) = _
    rw [hV0, show evalA t (U x : A.{u}) = F (x,t) from unitsA_apply.{u} ..]
    change normalize (readQ (qmat (lat (x,t)).val)) = _
    rw [readQ_qmat]
    simp [normalize, mem_sphere_zero_iff_norm.1 (lat (x,t)).property]
  have he s x t (ht : t = 0 ∨ t = 1) : (H (s,x,t)).imJ = 0 ∧ (H (s,x,t)).imK = 0 := by
    change (normalize (readQ (W (s,x,t)))).imJ = 0 ∧ (normalize (readQ (W (s,x,t)))).imK = 0
    have hd : (W (s,x,t)).IsDiag := diag_at.{u} (V (s,x) : A.{u}) t ht
    rw [readQ_diag hd]
    exact imZero _
  have h₁ x y t : H (1,x,t) = H (1,y,t) := by
    change normalize (readQ (evalA t (V (1,x) : A.{u}))) = normalize (readQ (evalA t (V (1,y) : A.{u})))
    rw [hV1, hV1]
  obtain ⟨K, hKn, hK0, hK1, hKe0, hKe1⟩ := fixEnds H hn he
    (fun x => (h₀ x 0).trans (latEndpoint x).1) (fun x => (h₀ x 1).trans (latEndpoint x).2) h₁
  obtain ⟨r, hr, hid⟩ := retract_of_lat K hKn (fun x t => (hK0 x t).trans (h₀ x t)) hK1 hKe0 hKe1
  exact noRet r hr hid

end OMA222

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222417.main) := by
  intro h
  have hA := h OMA222.A
  exact OMA222.obstruction ((hA.1.1 (hA.2.2 OMA222.connectedA)).2)
