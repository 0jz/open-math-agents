import OMAStatements.S_mo_228946

open OMA.S_mo_228946 MeasureTheory Set Filter
open scoped ENNReal Real InnerProductSpace ContDiff BigOperators Topology

namespace OMA.S_mo_228946
abbrev H := ↥h1Submodule
noncomputable abbrev L := Lp ℝ 2 (volume : Measure R3)
abbrev TF := TestFunction (⊤ : TopologicalSpace.Opens R3) ℝ ⊤
noncomputable def coord (f : H) (j : Fin 4) : L := f.val.ofLp j
noncomputable def coeff : H →ₗ[ℝ] L := (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 4 => L) 0).comp h1Submodule.subtype
noncomputable def pn (p : ℝ) (f : H) := (eLpNorm (coeff f) (ENNReal.ofReal p) volume).toReal
def pm (p : ℝ) (f : H) := MemLp (coeff f) (ENNReal.ofReal p) volume
noncomputable def dual (f : H) : H →L[ℝ] ℝ := innerSL ℝ f
lemma norm_dual (f : H) : ‖dual f‖ = ‖f‖ := innerSL_apply_norm ℝ f
lemma dual_smul (c : ℝ) (f : H) : dual (c • f) = c • dual f := by
  ext x
  exact real_inner_smul_left f x c

def rats (T : H →L[ℝ] ℝ) (p : ℝ) : Set ℝ := {r | ∃ f : H,
  f ≠ 0 ∧ pm p f ∧ r = |T f| / (‖f‖ + pn p f)}
lemma pn_nonneg (p : ℝ) (f : H) : 0 ≤ pn p f := ENNReal.toReal_nonneg
lemma denom_pos (p : ℝ) {f : H} (hf : f ≠ 0) : 0 < ‖f‖ + pn p f :=
  add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hf) (pn_nonneg p f)
lemma rats_upper (T : H →L[ℝ] ℝ) (p : ℝ) : ‖T‖ ∈ upperBounds (rats T p) := by
  rintro r ⟨f,hf,_,rfl⟩
  exact (div_le_iff₀ (denom_pos p hf)).mpr ((T.le_opNorm f).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (pn_nonneg p f)) (norm_nonneg T)))
lemma opt_nonneg (T : H →L[ℝ] ℝ) (p : ℝ) : 0 ≤ optimalConstant T p := by
  change 0 ≤ sSup (rats T p)
  by_cases he : (rats T p).Nonempty
  · obtain ⟨r, hr⟩ := he
    apply le_trans _ (le_csSup ⟨‖T‖, rats_upper T p⟩ hr)
    obtain ⟨f,hf,_,rfl⟩ := hr
    exact div_nonneg (abs_nonneg _) (denom_pos p hf).le
  · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty]
lemma opt_bound (T : H →L[ℝ] ℝ) (p : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f : H, pm p f → |T f| ≤ C * (‖f‖ + pn p f)) : optimalConstant T p ≤ C := by
  change sSup (rats T p) ≤ C
  by_cases he : (rats T p).Nonempty
  · apply csSup_le he
    rintro r ⟨f,hf,hm,rfl⟩
    exact (div_le_iff₀ (denom_pos p hf)).mpr (hb f hm)
  · rwa [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty]
lemma opt_spec (T : H →L[ℝ] ℝ) (p : ℝ) (f : H) (hm : pm p f) :
    |T f| ≤ optimalConstant T p * (‖f‖ + pn p f) := by
  by_cases hf : f = 0
  · subst f
    rw [map_zero, abs_zero]
    exact mul_nonneg (opt_nonneg T p) (add_nonneg (norm_nonneg _) (pn_nonneg p 0))
  apply (div_le_iff₀ (denom_pos p hf)).mp
  exact le_csSup ⟨‖T‖, rats_upper T p⟩ (show _ ∈ rats T p from ⟨f,hf,hm,rfl⟩)
lemma opt_le (T : H →L[ℝ] ℝ) (p : ℝ) : optimalConstant T p ≤ ‖T‖ :=
  opt_bound T p (norm_nonneg T) (fun f _ => (T.le_opNorm f).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pn_nonneg p f)) (norm_nonneg T)))
lemma opt_smul (T : H →L[ℝ] ℝ) (p c : ℝ) :
    optimalConstant (c • T) p = |c| * optimalConstant T p := by
  apply le_antisymm
  · apply opt_bound _ _ (mul_nonneg (abs_nonneg c) (opt_nonneg T p))
    intro f hf
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left (opt_spec T p f hf) (abs_nonneg c)
  · by_cases hc : c = 0
    · simpa [hc] using opt_nonneg (c • T) p
    have hh : optimalConstant T p ≤ |c|⁻¹ * optimalConstant (c • T) p := by
      apply opt_bound T p (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (opt_nonneg _ _))
      intro f hf
      rw [mul_assoc, le_inv_mul_iff₀ (abs_pos.mpr hc)]
      simpa [abs_mul] using opt_spec (c • T) p f hf
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hh
lemma opt_lip (p : ℝ) : LipschitzWith 1 (fun T : H →L[ℝ] ℝ => optimalConstant T p) := by
  have hh (T S : H →L[ℝ] ℝ) : optimalConstant T p ≤ optimalConstant S p + ‖T-S‖ := by
    apply opt_bound T p (add_nonneg (opt_nonneg S p) (norm_nonneg (T-S)))
    intro f hf
    have hx : T f = S f + (T-S) f := by simp
    have hs := opt_spec S p f hf
    have ht : |(T-S) f| ≤ ‖T-S‖ * ‖f‖ := (T-S).le_opNorm f
    have hw := mul_nonneg (norm_nonneg (T-S)) (pn_nonneg p f)
    rw [hx,add_mul]
    linarith [abs_add_le (S f) ((T-S) f)]
  apply LipschitzWith.of_dist_le_mul
  intro T S
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, abs_le]
  have h₁ := hh T S
  have h₂ : optimalConstant S p ≤ optimalConstant T p + ‖T-S‖ := by
    convert hh S T using 2
    exact norm_sub_rev T S
  constructor <;> linarith
lemma pm_smul (p c : ℝ) {f : H} (hf : pm p f) : pm p (c • f) := by
  unfold pm at *
  rw [map_smul]
  exact (memLp_congr_ae (Lp.coeFn_smul c (coeff f))).mpr (hf.const_smul c)
lemma pn_smul (p c : ℝ) (f : H) : pn p (c • f) = |c| * pn p f := by
  unfold pn
  rw [map_smul, eLpNorm_congr_ae (Lp.coeFn_smul c (coeff f)), eLpNorm_const_smul, ENNReal.toReal_mul]
  simp
lemma pm_add (p : ℝ) {f g : H} (hf : pm p f) (hg : pm p g) : pm p (f+g) := by
  unfold pm at *
  rw [map_add]
  exact (memLp_congr_ae (Lp.coeFn_add (coeff f) (coeff g))).mpr (hf.add hg)
lemma pn_add (p : ℝ) (hp : 1 ≤ p) {f g : H} (hf : pm p f) (hg : pm p g) :
    pn p (f+g) ≤ pn p f + pn p g := by
  unfold pm at hf hg
  unfold pn
  rw [map_add, eLpNorm_congr_ae (Lp.coeFn_add (coeff f) (coeff g)), ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top,hg.eLpNorm_ne_top⟩)
  exact eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by simpa using ENNReal.ofReal_le_ofReal hp)
lemma norm_unit {f : H} (hf : 0 < ‖f‖) : ‖‖f‖⁻¹ • f‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf), inv_mul_cancel₀ hf.ne']
lemma selfOpt {f : H} (hf : ‖f‖ = 1) {p B : ℝ} (hp : pm p f) (hB : pn p f ≤ B) :
    1 ≤ optimalConstant (dual f) p * (1+B) := by
  have h := opt_spec (dual f) p f hp
  change |⟪f,f⟫_ℝ| ≤ _ at h
  rw [real_inner_self_eq_norm_sq] at h
  change |‖f‖^2| ≤ _ at h
  rw [hf] at h
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right hB _) (opt_nonneg _ _))

noncomputable def dir (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
noncomputable def d (i : Fin 3) (v : R3 → ℝ) : R3 → ℝ := fun x => fderiv ℝ v x (dir i)
noncomputable def dt (i : Fin 3) (φ : TF) : TF := TestFunction.lineDerivCLM ℝ (dir i) φ
lemma dt_coe (i : Fin 3) (φ : TF) : ⇑(dt i φ) = d i φ := by
  funext x
  unfold dt d
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
lemma tf_mem (φ : TF) (p : ℝ≥0∞) : MemLp φ p volume :=
  φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
lemma d_mem (i : Fin 3) (φ : TF) : MemLp (d i φ) 2 volume := by rw [← dt_coe]; exact tf_mem _ _
noncomputable def D (i : Fin 3) (φ : TF) : L := (d_mem i φ).toLp _
noncomputable def U (φ : TF) : L := (tf_mem φ 2).toLp _
lemma U_ae (φ : TF) : ⇑(U φ) =ᵐ[volume] ⇑φ := MemLp.coeFn_toLp _
lemma D_ae (i : Fin 3) (φ : TF) : ⇑(D i φ) =ᵐ[volume] d i φ := MemLp.coeFn_toLp _
lemma inner_integral {u v : L} {f g : R3 → ℝ} (hu : ⇑u =ᵐ[volume] f)
    (hv : ⇑v =ᵐ[volume] g) : ⟪u,v⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  simp [hx,hy,mul_comm]
lemma inner_test (v : H1Data) (i : Fin 3) (u w : L) :
    ⟪WithLp.toLp 2 (fun j : Fin 4 => if j = 0 then w else if j = i.succ then u else 0),v⟫_ℝ =
      ⟪w,v.ofLp 0⟫_ℝ + ⟪u,v.ofLp i.succ⟫_ℝ := by
  rw [PiLp.inner_apply]
  fin_cases i <;> simp [Fin.sum_univ_succ]
lemma mem_graph (v : H1Data) : v ∈ h1Submodule ↔ ∀ i : Fin 3, ∀ φ : TF,
    ⟪D i φ, v.ofLp 0⟫_ℝ + ⟪U φ, v.ofLp i.succ⟫_ℝ = 0 := by
  unfold h1Submodule
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_test]
  constructor
  · intro h i φ
    exact h i φ (tf_mem φ 2) (d_mem i φ)
  · intro h i φ hu hd
    exact h i φ
lemma mem_graph_int (v : H1Data) : v ∈ h1Submodule ↔ ∀ i : Fin 3, ∀ φ : TF,
    (∫ x, d i φ x * v.ofLp 0 x) + (∫ x, φ x * v.ofLp i.succ x) = 0 := by
  rw [mem_graph]
  simp only [inner_integral (D_ae _ _) EventuallyEq.rfl, inner_integral (U_ae _) EventuallyEq.rfl]
noncomputable def graph (φ : TF) : H := by
  refine ⟨WithLp.toLp 2 (Fin.cases (U φ) (fun i => D i φ)), ?_⟩
  rw [mem_graph]
  intro i ψ
  change ⟪D i ψ,U φ⟫_ℝ + ⟪U ψ,D i φ⟫_ℝ = 0
  rw [inner_integral (D_ae i ψ) (U_ae φ), inner_integral (U_ae ψ) (D_ae i φ)]
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := ⇑ψ) (g := ⇑φ) (v := dir i) ((d_mem i ψ).integrable_mul (tf_mem φ 2))
    ((tf_mem ψ 2).integrable_mul (d_mem i φ)) ((tf_mem ψ 2).integrable_mul (tf_mem φ 2))
    (fun x _ => ψ.contDiff.differentiable (by simp) x) (fun x _ => φ.contDiff.differentiable (by simp) x)
  change (∫ x, ψ x * d i φ x) = - (∫ x, d i ψ x * φ x) at hh
  linarith
noncomputable def el (φ : TF) (p : ℝ) := (eLpNorm φ (ENNReal.ofReal p) volume).toReal
lemma graph_pm (p : ℝ) (φ : TF) : pm p (graph φ) := (memLp_congr_ae (U_ae φ)).mpr (tf_mem φ _)
lemma graph_pn (p : ℝ) (φ : TF) : pn p (graph φ) = el φ p := congrArg ENNReal.toReal (eLpNorm_congr_ae (U_ae φ))
lemma graph_inner (φ : TF) (f : H) : ⟪graph φ, f⟫_ℝ =
    ⟪U φ, coord f 0⟫_ℝ + ∑ i, ⟪D i φ, coord f i.succ⟫_ℝ := by
  change ⟪(graph φ).val,f.val⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  rfl
lemma D_eq (i : Fin 3) (φ : TF) : D i φ = U (dt i φ) := by
  apply Lp.ext
  exact (D_ae i φ).trans ((U_ae (dt i φ)).trans (EventuallyEq.of_eq (dt_coe i φ))).symm
lemma innerForcing (φ : TF) (f : H) : ⟪graph φ, f⟫_ℝ = (∫ x, φ x * coord f 0 x) -
    ∑ i, ∫ x, d i (d i φ) x * coord f 0 x := by
  rw [graph_inner, inner_integral (U_ae φ) EventuallyEq.rfl, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [D_eq i φ]
  have hh : ⟪D i (dt i φ),coord f 0⟫_ℝ + ⟪U (dt i φ),coord f i.succ⟫_ℝ = 0 :=
    (mem_graph _).mp f.property i (dt i φ)
  rw [inner_integral (D_ae i (dt i φ)) EventuallyEq.rfl, dt_coe i φ] at hh
  linarith
lemma prodBound {g u : R3 → ℝ} (hu : Integrable u volume) {C : ℝ}
    (hb : ∀ x, |g x| ≤ C) : |∫ x, g x * u x| ≤ C * ∫ x, ‖u x‖ := by
  calc
    _ ≤ ∫ x, ‖g x * u x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖u x‖ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) (hu.norm.const_mul C)
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    _ = _ := integral_const_mul _ _
lemma forcingBound (φ : TF) (f : H) (hf : pm 1 f) {C : ℝ}
    (hb : ∀ x, |φ x| ≤ C) (hd : ∀ i x, |d i (d i φ) x| ≤ C) :
    |dual (graph φ) f| ≤ 4 * C * pn 1 f := by
  have hmem : MemLp (coord f 0) 1 volume := by simpa [pm,coeff,coord] using hf
  have hu := memLp_one_iff_integrable.mp hmem
  have he : pn 1 f = ∫ x, ‖coord f 0 x‖ := by
    change (eLpNorm (coord f 0) (ENNReal.ofReal 1) volume).toReal = _
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hu.aestronglyMeasurable]
  change |⟪graph φ,f⟫_ℝ| ≤ _
  rw [innerForcing, he]
  calc
    _ ≤ |∫ x, φ x * coord f 0 x| + |∑ i, ∫ x, d i (d i φ) x * coord f 0 x| := abs_sub _ _
    _ ≤ C * (∫ x, ‖coord f 0 x‖) + ∑ i : Fin 3, C * (∫ x, ‖coord f 0 x‖) := by
      apply add_le_add (prodBound hu hb)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _ => prodBound hu (hd i)
    _ = _ := by simp; ring

noncomputable def tfComp (φ : TF) (A : R3 ≃L[ℝ] R3) : TF :=
  ⟨φ ∘ A, φ.contDiff.comp A.contDiff, φ.hasCompactSupport.comp_homeomorph A.toHomeomorph, by simp⟩
lemma d_comp (φ : TF) (A : R3 ≃L[ℝ] R3) {s : Fin 3 → ℝ}
    (hA : ∀ i, A (dir i) = s i • dir i) (i : Fin 3) (x : R3) : d i (tfComp φ A) x = s i * d i φ (A x) := by
  unfold d
  change (fderiv ℝ (⇑φ ∘ ⇑A) x) (dir i) = _
  rw [fderiv_comp x (φ.contDiff.differentiable (by simp) _) A.differentiableAt]
  change ((fderiv ℝ (⇑φ) (A x)) ∘SL fderiv ℝ (⇑A.toContinuousLinearMap) x) (dir i) = _
  rw [A.toContinuousLinearMap.fderiv]
  simp [hA]
lemma dd_comp (φ : TF) (A : R3 ≃L[ℝ] R3) {s : Fin 3 → ℝ}
    (hA : ∀ i, A (dir i) = s i • dir i) (i : Fin 3) (x : R3) :
    d i (d i (tfComp φ A)) x = s i ^ 2 * d i (d i φ) (A x) := by
  have h : d i (tfComp φ A) = s i • ⇑(tfComp (dt i φ) A) := by
    funext y
    rw [d_comp φ A hA]
    change _ = s i * (⇑(dt i φ)) (A y)
    rw [dt_coe]
  rw [h]
  have hd := (tfComp (dt i φ) A).contDiff.differentiable (by simp) x
  unfold d at *
  rw [fderiv_const_smul (c := s i) hd]
  change s i * d i (tfComp (dt i φ) A) x = s i ^ 2 * d i (d i φ) (A x)
  rw [d_comp _ A hA, dt_coe]
  ring
noncomputable def bb : ContDiffBump (0 : R3) := ⟨1,2,by norm_num,by norm_num⟩
noncomputable def bumpTF : TF := ⟨bb,bb.contDiff,bb.hasCompactSupport,by simp⟩
lemma bb_one : bb (0 : R3) = 1 := bb.one_of_mem_closedBall (by simp [bb])

-- Cutoff approximation in the graph norm.
lemma cutm (χ : TF) (g : L) : MemLp (⇑χ * ⇑g) 2 volume := (Lp.memLp g).mul (tf_mem χ ∞)
noncomputable def cutc (χ : TF) (g : L) : L := (cutm χ g).toLp _
lemma cutc_ae (χ : TF) (g : L) : ⇑(cutc χ g) =ᵐ[volume] ⇑χ * ⇑g := MemLp.coeFn_toLp _
noncomputable def tfMul (χ ψ : TF) : TF :=
  ⟨⇑χ * ⇑ψ, χ.contDiff.mul ψ.contDiff, χ.hasCompactSupport.mul_right, by simp⟩
lemma d_mul (χ ψ : TF) (i : Fin 3) (x : R3) : d i (tfMul χ ψ) x = d i χ x * ψ x + χ x * d i ψ x := by
  unfold d
  change (fderiv ℝ (⇑χ * ⇑ψ) x) (dir i) = _
  rw [fderiv_mul (χ.contDiff.differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) x)]
  simp [mul_comm,add_comm]
lemma int_swap (u : L) (φ ψ : TF) : Integrable (fun x => φ x * (ψ x * u x)) volume := by
  exact (Lp.memLp u).integrable_mul (tf_mem (tfMul φ ψ) 2) |>.congr (Eventually.of_forall fun x => by
    change u x * (φ x * ψ x) = φ x * (ψ x * u x)
    ring)
lemma integral_add_pi {f g : R3 → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    integral volume (f + g) = (∫ x, f x) + ∫ x, g x := integral_add hf hg
lemma local_cut (χ : TF) (f : H) (i : Fin 3) (ψ : TF) :
      (∫ x, d i ψ x * (χ x * coord f 0 x)) +
      (∫ x, ψ x * ((χ x * coord f i.succ x) + (d i χ x * coord f 0 x))) = 0 := by
  have h := (mem_graph_int _).mp f.property i (tfMul χ ψ)
  change (∫ x, d i (tfMul χ ψ) x * coord f 0 x) + (∫ x, tfMul χ ψ x * coord f i.succ x) = 0 at h
  have hA : (fun x => d i (tfMul χ ψ) x * coord f 0 x) =
      (fun x => ψ x * (d i χ x * coord f 0 x)) + (fun x => d i ψ x * (χ x * coord f 0 x)) := by
    funext x
    rw [d_mul]
    change _ = ψ x * (d i χ x * coord f 0 x) + d i ψ x * (χ x * coord f 0 x)
    ring
  have hB : (fun x => tfMul χ ψ x * coord f i.succ x) = fun x => ψ x * (χ x * coord f i.succ x) := by
    funext x
    change (χ x * ψ x) * coord f i.succ x = _
    ring
  have hC : (fun x => ψ x * (χ x * coord f i.succ x + d i χ x * coord f 0 x)) =
      (fun x => ψ x * (χ x * coord f i.succ x)) + (fun x => ψ x * (d i χ x * coord f 0 x)) := by
    funext x
    exact mul_add ..
  have hI := int_swap (coord f 0) ψ (dt i χ)
  have hJ := int_swap (coord f 0) (dt i ψ) χ
  rw [dt_coe] at hI hJ
  rw [hA,hB,integral_add_pi hI hJ] at h
  rw [hC,integral_add_pi (int_swap (coord f i.succ) ψ χ) hI]
  linarith
noncomputable def cut (χ : TF) (f : H) : H := by
  refine ⟨WithLp.toLp 2 (Fin.cases (cutc χ (coord f 0))
    (fun i => cutc χ (coord f i.succ) + cutc (dt i χ) (coord f 0))), ?_⟩
  rw [mem_graph_int]
  intro i ψ
  change (∫ x, d i ψ x * cutc χ (coord f 0) x) +
    (∫ x, ψ x * (cutc χ (coord f i.succ) + cutc (dt i χ) (coord f 0)) x) = 0
  rw [← local_cut χ f i ψ]
  congr 1
  · apply integral_congr_ae
    filter_upwards [cutc_ae χ (coord f 0)] with x hx
    rw [hx]
    rfl
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (cutc χ (coord f i.succ)) (cutc (dt i χ) (coord f 0)),
      cutc_ae χ (coord f i.succ), cutc_ae (dt i χ) (coord f 0)] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.mul_apply, Pi.mul_apply, dt_coe]
lemma cut_pm (f : H) (χ : TF) : pm 1 (cut χ f) := by
  unfold pm
  rw [ENNReal.ofReal_one]
  exact (memLp_congr_ae (cutc_ae χ (coord f 0))).mpr ((Lp.memLp _).mul (tf_mem χ 2))
lemma twoConv {g : ℕ → R3 → ℝ} {u : R3 → ℝ} (hg : ∀ n, MemLp (g n) 2 volume)
    (hu : MemLp u 2 volume) {bound : R3 → ℝ} (hb : Integrable bound volume)
    (hbd : ∀ n, ∀ᵐ x ∂volume, (g n x - u x)^2 ≤ bound x)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => (hg n).toLp _) atTop (𝓝 (hu.toLp _)) := by
  have hnorm (n : ℕ) : ‖(hg n).toLp _ - hu.toLp _‖ ^ 2 = ∫ x, (g n x - u x)^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hg n).toLp _) (hu.toLp _), (hg n).coeFn_toLp, hu.coeFn_toLp] with x h0 h1 h2
    rw [h0,Pi.sub_apply,h1,h2]
    simp [pow_two]
  have hlim : Tendsto (fun n => ∫ x, (g n x - u x)^2) atTop (𝓝 (∫ x : R3, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence bound
    · intro n
      exact (((hg n).aestronglyMeasurable.sub hu.aestronglyMeasurable).pow 2)
    · exact hb
    · intro n
      filter_upwards [hbd n] with x hx
      simpa using hx
    · filter_upwards [] with x
      simpa using ((ht x).sub_const (u x)).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [integral_zero] at hlim
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simpa [Function.comp_def, ← hnorm, Real.sqrt_sq (norm_nonneg _)] using hh
lemma cutc_conv (χ : ℕ → TF) (g : L) {C c : ℝ} (hb : ∀ n x, |χ n x| ≤ C)
    (ht : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 c)) :
    Tendsto (fun n => cutc (χ n) g) atTop (𝓝 (c • g)) := by
  have hu : MemLp (c • ⇑g) 2 volume := (Lp.memLp g).const_smul c
  have he : hu.toLp _ = c • g := Lp.ext ((hu.coeFn_toLp).trans (Lp.coeFn_smul c g).symm)
  rw [← he]
  refine twoConv (fun n => cutm (χ n) g) hu (bound := fun x => (C + |c|)^2 * (g x)^2) ?_ ?_ ?_
  · exact ((memLp_two_iff_integrable_sq (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)).const_mul _
  · intro n
    filter_upwards [] with x
    change (χ n x * g x - c * g x)^2 ≤ _
    rw [← sub_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hh := (abs_sub (χ n x) c).trans (add_le_add_left (hb n x) |c|)
    simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hh 2)
  · intro x
    exact (ht x).mul_const (g x)
noncomputable def cutK (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
lemma cutK_pos (n : ℕ) : 0 < cutK n := by unfold cutK; positivity
lemma cutK_le (n : ℕ) : cutK n ≤ 1 := by
  unfold cutK
  exact (inv_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
lemma cutK_lim : Tendsto cutK atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
noncomputable def cutA (n : ℕ) : R3 ≃L[ℝ] R3 :=
  (LinearEquiv.smulOfNeZero ℝ R3 (cutK n) (cutK_pos n).ne').toContinuousLinearEquiv
noncomputable def chi (n : ℕ) : TF := tfComp bumpTF (cutA n)
lemma chi_lim (x : R3) : Tendsto (fun n => chi n x) atTop (𝓝 1) := by
  have hh := cutK_lim.smul_const x
  have h := bumpTF.contDiff.continuous.continuousAt.tendsto.comp hh
  change Tendsto (fun n => bb (cutK n • x)) atTop (𝓝 (bb (0 • x))) at h
  rwa [zero_smul, bb_one] at h
lemma chi_bound (n : ℕ) (x : R3) : |chi n x| ≤ 1 := by
  change |bb (cutA n x)| ≤ 1
  rw [abs_of_nonneg bb.nonneg]
  exact bb.le_one
lemma dchi_est (i : Fin 3) :
    ∃ C : ℝ, (∀ n x, |dt i (chi n) x| ≤ C) ∧ (∀ x, Tendsto (fun n => dt i (chi n) x) atTop (𝓝 0)) := by
  obtain ⟨C,hC⟩ := (dt i bumpTF).hasCompactSupport.exists_bound_of_continuous (dt i bumpTF).contDiff.continuous
  have he (n : ℕ) (x : R3) : dt i (chi n) x = cutK n * dt i bumpTF (cutK n • x) := by
    simp only [← show ∀ φ : TF, ∀ y, d i φ y = dt i φ y from fun φ y => congrFun (dt_coe i φ).symm y]
    exact d_comp bumpTF (cutA n) (s := fun _ => cutK n) (fun _ => rfl) i x
  refine ⟨C, ?_, ?_⟩
  · intro n x
    rw [he,abs_mul,abs_of_pos (cutK_pos n)]
    exact (mul_le_mul_of_nonneg_right (cutK_le n) (abs_nonneg _)).trans (by simpa [Real.norm_eq_abs] using hC (cutK n • x))
  · intro x
    simp_rw [he]
    have hh := (dt i bumpTF).contDiff.continuous.continuousAt.tendsto.comp (cutK_lim.smul_const x)
    simpa using cutK_lim.mul hh
lemma cut_lim (f : H) : Tendsto (fun n => cut (chi n) f) atTop (𝓝 f) := by
  have h0 (g : L) : Tendsto (fun n => cutc (chi n) g) atTop (𝓝 g) := by
    simpa only [one_smul] using cutc_conv chi g chi_bound chi_lim
  have h1 (i : Fin 3) (g : L) : Tendsto (fun n => cutc (dt i (chi n)) g) atTop (𝓝 0) := by
    obtain ⟨C,hC,ht⟩ := dchi_est i
    simpa only [zero_smul] using cutc_conv (fun n => dt i (chi n)) g hC ht
  apply tendsto_subtype_rng.mpr
  have hh : Tendsto (fun n => (cut (chi n) f).val.ofLp) atTop (𝓝 f.val.ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact h0 _
    · change Tendsto (fun n => cutc (chi n) (coord f i.succ) + cutc (dt i (chi n)) (coord f 0)) atTop (𝓝 (coord f i.succ))
      simpa only [add_zero] using (h0 (coord f i.succ)).add (h1 i (coord f 0))
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => L)).tendsto _).comp hh
lemma opt_pos (T : H →L[ℝ] ℝ) (hn : 0 < ‖T‖) : 0 < optimalConstant T 1 := by
  by_contra! he
  have hz : optimalConstant T 1 = 0 := le_antisymm he (opt_nonneg T 1)
  have heT : T = 0 := by
    ext f
    have hh (n : ℕ) : T (cut (chi n) f) = 0 := by
      have hh := opt_spec T 1 _ (cut_pm f (chi n))
      rwa [hz, zero_mul, abs_nonpos_iff] at hh
    have lim := (T.continuous.tendsto f).comp (cut_lim f)
    have lim0 : Tendsto (fun n => T (cut (chi n) f)) atTop (𝓝 0) := by simp [hh]
    exact tendsto_nhds_unique lim lim0
  rw [heT,ContinuousLinearMap.opNorm_zero] at hn
  exact (lt_irrefl _) hn

-- Anisotropic dilations with one large directional derivative.
noncomputable def equivPi := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
noncomputable def piDiag (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero ℝ ℝ (s i) (hs i))
noncomputable def diag (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) : R3 ≃L[ℝ] R3 :=
  ((equivPi.trans (piDiag s hs)).trans equivPi.symm).toContinuousLinearEquiv
lemma diag_apply (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) (x : R3) (i : Fin 3) : (diag s hs x) i = s i * x i := rfl
lemma diag_dir (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) (i : Fin 3) : diag s hs (dir i) = s i • dir i := by
  ext j
  simp only [diag_apply, PiLp.smul_apply, dir, EuclideanSpace.single_apply]
  split <;> simp_all
lemma piDiag_det (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) : LinearMap.det (piDiag s hs).toLinearMap = ∏ i, s i := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)), ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp [piDiag, Matrix.diagonal_apply]
  split <;> simp_all
lemma diag_det (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    LinearMap.det (diag s hs).toLinearEquiv.toLinearMap = ∏ i, s i := by
  rw [← piDiag_det s hs, ← LinearMap.det_conj (piDiag s hs).toLinearMap equivPi.symm]
  rfl
lemma diag_map (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) :
    Measure.map (diag s (fun i => (hs i).ne')) volume = ENNReal.ofReal (∏ i, s i)⁻¹ • volume := by
  let g := diag s (fun i => (hs i).ne')
  change Measure.map g volume = _
  ext K hK
  rw [Measure.map_apply g.continuous.measurable hK, Measure.smul_apply]
  have hh : ⇑g.symm '' K = ⇑g ⁻¹' K := g.toEquiv.image_symm_eq_preimage K
  rw [← hh, Measure.addHaar_image_continuousLinearEquiv volume g.symm]
  change ENNReal.ofReal |LinearMap.det g.toLinearEquiv.symm.toLinearMap| * volume K = _
  have hpos : 0 < (∏ i, s i)⁻¹ := inv_pos.mpr (Finset.prod_pos fun i _ => hs i)
  rw [LinearEquiv.det_coe_symm, show LinearMap.det g.toLinearEquiv.toLinearMap = ∏ i, s i from diag_det _ _, abs_of_pos hpos]
  rfl
noncomputable def sizes (b a : ℝ) : Fin 3 → ℝ := ![a, a⁻¹, ((b*a)^2)⁻¹]
lemma sizes_pos (b a : ℝ) (hb : 0 < b) (ha : 0 < a) (i : Fin 3) : 0 < sizes b a i := by
  fin_cases i <;> simp [sizes] <;> positivity
lemma sizes_le (b a : ℝ) (hb : 0 < b) (ha : 1 ≤ a) (hba : b⁻¹ ≤ a) (i : Fin 3) : sizes b a i ≤ a := by
  have haa : 0 < a := by linarith
  have hbb : 1 ≤ b*a := by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hb).mp hba
  fin_cases i
  · simp [sizes]
  · exact (inv_le_one₀ haa).mpr ha |>.trans ha
  · exact (inv_le_one₀ (by positivity)).mpr (by nlinarith : 1 ≤ (b*a)^2) |>.trans ha
lemma sizes_prod (b a : ℝ) (ha : 0 < a) : (∏ i, sizes b a i)⁻¹ = (b*a)^2 := by
  simp [sizes, Fin.prod_univ_succ, ha.ne']
lemma scalingNorm {f : R3 → ℝ} (hf : Continuous f) (A : R3 ≃L[ℝ] R3) {k p : ℝ} (hk : 0 ≤ k) (hp : 0 < p)
    (hA : Measure.map A volume = ENNReal.ofReal k • volume) :
    (eLpNorm (f ∘ A) (ENNReal.ofReal p) volume).toReal = k ^ (p⁻¹) * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable A.continuous.measurable.aemeasurable,
      hA, eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top]
  simp [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le, hk, one_div]
noncomputable def base : TF := by
  let l : R3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0
  exact ⟨⇑bumpTF * ⇑l, bumpTF.contDiff.mul l.contDiff, bumpTF.hasCompactSupport.mul_right, by simp⟩
lemma base_deriv : d 0 base 0 = 1 := by
  let l : R3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0
  change (fderiv ℝ (⇑bumpTF * ⇑l) 0) (dir 0) = 1
  rw [fderiv_mul (bumpTF.contDiff.differentiable (by simp) 0) l.differentiableAt, l.fderiv]
  have ho : bumpTF 0 = 1 := bb_one
  simp [ho,l,dir]
lemma base_pos : 0 < ‖D 0 base‖ := by
  rw [D, Lp.norm_toLp, ← dt_coe]
  let ψ := dt 0 base
  have hm : MemLp ψ 2 volume := tf_mem ψ 2
  apply ENNReal.toReal_pos _ hm.eLpNorm_ne_top
  intro hz
  have he := (eLpNorm_eq_zero_iff hm.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hz
  change ∀ᵐ x ∂volume, ψ x = 0 at he
  have h1 : volume (Function.support (⇑ψ)) = 0 := ae_iff.mp he
  have hu : IsOpen (Function.support (⇑ψ)) := isOpen_ne_fun ψ.contDiff.continuous continuous_const
  have hn : (Function.support (⇑ψ)).Nonempty := ⟨0, by
    change (⇑(dt 0 base)) 0 ≠ 0
    rw [dt_coe, base_deriv]
    norm_num⟩
  exact (hu.measure_pos volume hn).ne' h1
lemma base_bound : ∃ C : ℝ, 0 ≤ C ∧ (∀ x, |base x| ≤ C) ∧ (∀ i x, |d i (d i base) x| ≤ C) := by
  obtain ⟨C,hC⟩ := base.hasCompactSupport.exists_bound_of_continuous base.contDiff.continuous
  have hh (i : Fin 3) := (dt i (dt i base)).hasCompactSupport.exists_bound_of_continuous (dt i (dt i base)).contDiff.continuous
  choose K hK using hh
  have hnn (i : Fin 3) : 0 ≤ K i := (norm_nonneg _).trans (hK i 0)
  refine ⟨max C (∑ i, K i), le_trans ((norm_nonneg _).trans (hC 0)) (le_max_left _ _), ?_, ?_⟩
  · intro x
    exact (hC x).trans (le_max_left _ _)
  · intro i x
    have hx := hK i x
    change |(⇑(dt i (dt i base))) x| ≤ K i at hx
    rw [dt_coe,dt_coe] at hx
    exact hx.trans ((Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)).trans (le_max_right _ _))
lemma rpow_small (p : ℝ) (hp : 1 < p) (b C ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ a : ℝ, 1 ≤ a ∧ b⁻¹ ≤ a ∧ ((b*a)^2)^p⁻¹ * C ≤ ε * a^2 := by
  have hi : p⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hp
  have ht := tendsto_rpow_neg_atTop (show 0 < 2 - 2 * p⁻¹ by linarith)
  have hv : Tendsto (fun a : ℝ => ((b^2)^p⁻¹ * C) * a^(2*p⁻¹-2)) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_const_nhds.mul ht
  obtain ⟨a,ha,hau,har⟩ : ∃ a : ℝ, 1 ≤ a ∧ b⁻¹ ≤ a ∧ ((b^2)^p⁻¹ * C) * a^(2*p⁻¹-2) < ε :=
    ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop b⁻¹).and (hv.eventually (gt_mem_nhds hε)))).exists
  refine ⟨a,ha,hau,?_⟩
  have hap : 0 < a := by linarith
  rw [mul_pow, Real.mul_rpow (by positivity) (by positivity)]
  have hpow : (a^2)^p⁻¹ = a^(2*p⁻¹-2) * a^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hap, ← Real.rpow_mul hap.le]
    congr 1
    push_cast
    ring
  rw [hpow]
  calc
    _ = (((b^2)^p⁻¹ * C) * a^(2*p⁻¹-2)) * a^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right har.le (sq_nonneg _)

set_option maxHeartbeats 800000 in
lemma dilute {C : ℝ} (hC : 0 ≤ C) (hC₀ : ∀ x, |base x| ≤ C) (hC₁ : ∀ i x, |d i (d i base) x| ≤ C)
    {p b ε : ℝ} (hp : 1 < p) (hb : 0 < b) (hε : 0 < ε) :
    ∃ z : H, ‖z‖ = 1 ∧ pm p z ∧ pn p z ≤ ε ∧ pm 1 z ∧ pn 1 z ≤ b * el base 1 / ‖D 0 base‖ ∧
      optimalConstant (dual z) 1 ≤ 4*C/(b*‖D 0 base‖) := by
  let Δ := ‖D 0 base‖
  have hD : 0 < Δ := base_pos
  obtain ⟨a,ha,hba,he⟩ := rpow_small p hp b (el base p) (ε * (b*Δ)) hb (by positivity)
  have ha' : 0 < a := by linarith
  let s := sizes b a
  let A := diag s (fun i => (sizes_pos b a hb ha' i).ne')
  have hA : Measure.map A volume = ENNReal.ofReal ((b*a)^2) • volume := by
    rw [show Measure.map A volume = ENNReal.ofReal (∏ i, s i)⁻¹ • volume from diag_map s (sizes_pos b a hb ha'), sizes_prod b a ha']
  let φ := tfComp base A
  let f := graph φ
  have ds (i : Fin 3) : A (dir i) = s i • dir i := diag_dir _ _ i
  have hScale (q : ℝ) (hq : 0 < q) : pn q f = ((b*a)^2)^q⁻¹ * el base q :=
    (graph_pn q φ).trans (scalingNorm base.contDiff.continuous A (sq_nonneg _) hq hA)
  have hn : (b*a^2)*Δ ≤ ‖f‖ := by
    have heq : d 0 φ = a • (d 0 base ∘ A) := by
      funext x
      rw [d_comp base A ds]
      rfl
    have hdc : Continuous (d 0 base) := by rw [← dt_coe]; exact (dt 0 base).contDiff.continuous
    have hpow : ((b*a)^2)^(1/(2:ℝ)) = b*a := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hsc := scalingNorm hdc A (sq_nonneg _) (by norm_num : 0 < (2:ℝ)) hA
    norm_num only [ENNReal.ofReal_ofNat] at hsc
    have hnorm : ‖D 0 φ‖ = (b*a^2)*Δ := by
      dsimp [Δ,D]
      have haen : ‖a‖ₑ.toReal = a := by simp [Real.norm_eq_abs, abs_of_pos ha']
      rw [Lp.norm_toLp, Lp.norm_toLp, heq, eLpNorm_const_smul, ENNReal.toReal_mul, hsc, hpow, haen]
      ring
    rw [← hnorm]
    exact PiLp.norm_apply_le f.val ((0 : Fin 3).succ)
  have hn' : 0 < ‖f‖ := lt_of_lt_of_le (by positivity) hn
  have hbφ (x : R3) : |φ x| ≤ a^2*C := (hC₀ _).trans (by nlinarith [mul_nonneg hC (show 0 ≤ a^2-1 by nlinarith)])
  have hdφ (i : Fin 3) (x : R3) : |d i (d i φ) x| ≤ a^2*C := by
    change |d i (d i (tfComp base A)) x| ≤ _
    rw [dd_comp base A ds, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (sizes_pos b a hb ha' i).le (sizes_le b a hb ha hba i) 2)
      (hC₁ i _) (abs_nonneg _) (sq_nonneg _)
  let z := ‖f‖⁻¹ • f
  have ep (q : ℝ) : pn q z = pn q f / ‖f‖ := by
    rw [show z = ‖f‖⁻¹ • f from rfl, pn_smul, abs_of_pos (inv_pos.mpr hn'), div_eq_inv_mul]
  refine ⟨z,norm_unit hn',pm_smul p _ (graph_pm p φ),?_,pm_smul 1 _ (graph_pm 1 φ),?_,?_⟩
  · rw [ep,div_le_iff₀ hn',hScale p (by linarith)]
    exact he.trans (by rw [show ε*(b*Δ)*a^2 = ε*((b*a^2)*Δ) from by ring]; exact mul_le_mul_of_nonneg_left hn hε.le)
  · rw [ep,div_le_iff₀ hn',hScale 1 zero_lt_one,inv_one,Real.rpow_one]
    have hU : 0 ≤ el base 1 := ENNReal.toReal_nonneg
    calc
      _ = (b * el base 1 / Δ) * ((b*a^2)*Δ) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  · have hOpt : optimalConstant (dual f) 1 ≤ 4*(a^2*C) := by
      apply opt_bound _ _ (by positivity)
      intro g hg
      exact (forcingBound φ g hg hbφ hdφ).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg g)) (by positivity))
    rw [show z = ‖f‖⁻¹ • f from rfl,dual_smul,opt_smul,abs_of_pos (inv_pos.mpr hn'),← div_eq_inv_mul]
    apply (div_le_iff₀ hn').mpr
    calc
      _ ≤ 4*(a^2*C) := hOpt
      _ = (4*C/(b*Δ)) * ((b*a^2)*Δ) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

lemma path_norm {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : 0 ≤ ⟪f,g⟫_ℝ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1/2 ≤ ‖(1-t) • f + t • g‖ := by
  let v := (1-t) • f + t • g
  have hb : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h1 : 1-t ≤ ⟪f,v⟫_ℝ := by
    dsimp [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change 1-t ≤ (1-t) * ‖f‖^2 + t*⟪f,g⟫_ℝ
    rw [hf]
    nlinarith [mul_nonneg ht.1 hfg]
  have h2 : t ≤ ⟪v,g⟫_ℝ := by
    dsimp [v]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change t ≤ (1-t)*⟪f,g⟫_ℝ + t*‖g‖^2
    rw [hg]
    nlinarith [mul_nonneg hb hfg]
  have h1' := real_inner_le_norm f v
  have h2' := real_inner_le_norm v g
  rw [hf,one_mul] at h1'
  rw [hg,mul_one] at h2'
  linarith
lemma pathIVT (p ε m : ℝ) (hp : 1 ≤ p) {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hmf : pm p f) (hmg : pm p g) (hpf : pn p f ≤ ε) (hpg : pn p g ≤ ε)
    (hfg : 0 ≤ ⟪f,g⟫_ℝ) (hl : optimalConstant (dual f) 1 ≤ m) (hh : m ≤ optimalConstant (dual g) 1) :
    ∃ z : H, ‖z‖ = 1 ∧ pm p z ∧ pn p z ≤ 2*ε ∧ optimalConstant (dual z) 1 = m := by
  let v (t : ℝ) := (1-t) • f + t • g
  let z (t : ℝ) := ‖v t‖⁻¹ • v t
  have hvc : Continuous v := by dsimp [v]; fun_prop
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < ‖v t‖ :=
    lt_of_lt_of_le (by norm_num) (path_norm hf hg hfg t ht)
  have hz : ContinuousOn z (Icc (0 : ℝ) 1) :=
    (hvc.norm.continuousOn.inv₀ (fun t ht => (hn t ht).ne')).smul hvc.continuousOn
  have hd : Continuous (fun x : H => dual x) := (innerSL ℝ).continuous
  have hFun := (opt_lip 1).continuous.comp_continuousOn (hd.comp_continuousOn hz)
  have h0 : z 0 = f := by
    have hv : v 0 = f := by simp [v]
    change ‖v 0‖⁻¹ • v 0 = f
    rw [hv,hf,inv_one,one_smul]
  have h1 : z 1 = g := by
    have hv : v 1 = g := by simp [v]
    change ‖v 1‖⁻¹ • v 1 = g
    rw [hv,hg,inv_one,one_smul]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hFun
    (show m ∈ Icc (optimalConstant (dual (z 0)) 1) (optimalConstant (dual (z 1)) 1) by simpa [h0,h1] using And.intro hl hh)
  have hmv := pm_add p (pm_smul p (1-t) hmf) (pm_smul p t hmg)
  refine ⟨z t,norm_unit (hn t ht),pm_smul p _ hmv,?_,he⟩
  have hb : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hvp : pn p (v t) ≤ ε := by
    calc
      _ ≤ _ := pn_add p hp (pm_smul p (1-t) hmf) (pm_smul p t hmg)
      _ = (1-t)*pn p f + t*pn p g := by rw [pn_smul,pn_smul,abs_of_nonneg hb,abs_of_nonneg ht.1]
      _ ≤ (1-t)*ε + t*ε := add_le_add (mul_le_mul_of_nonneg_left hpf hb) (mul_le_mul_of_nonneg_left hpg ht.1)
      _ = ε := by ring
  rw [show z t = ‖v t‖⁻¹ • v t from rfl,pn_smul,abs_of_pos (inv_pos.mpr (hn t ht))]
  calc
    _ ≤ ‖v t‖⁻¹ * ε := mul_le_mul_of_nonneg_left hvp (by positivity)
    _ ≤ 2 * ε := by
      apply mul_le_mul_of_nonneg_right _ ((pn_nonneg p f).trans hpf)
      rw [inv_le_iff_one_le_mul₀ (hn t ht)]
      have h := path_norm hf hg hfg t ht
      change (1:ℝ)/2 ≤ ‖v t‖ at h
      linarith
lemma realize (p m ε : ℝ) (hp : 1 < p) (hm : 0 < m) (hm' : m < 1) (hε : 0 < ε) :
    ∃ z : H, ‖z‖ = 1 ∧ pm p z ∧ pn p z ≤ 2*ε ∧ optimalConstant (dual z) 1 = m := by
  obtain ⟨C,hC,hC₀,hC₁⟩ := base_bound
  let Δ := ‖D 0 base‖
  have hD : 0 < Δ := base_pos
  let U₁ := el base 1
  have hU : 0 ≤ U₁ := ENNReal.toReal_nonneg
  let b := (4*C+1)/(m*Δ)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨f,hf,hfm,hfp,_,_,hfl⟩ := dilute hC hC₀ hC₁ hp hb hε
  have hl : optimalConstant (dual f) 1 ≤ m := by
    apply hfl.trans
    apply (div_le_iff₀ (mul_pos hb hD)).mpr
    have he : m * (b*Δ) = 4*C+1 := by dsimp [b]; field_simp
    linarith
  let b' := (1-m)*Δ/(U₁+1)
  have hb' : 0 < b' := by dsimp [b']; positivity
  obtain ⟨g,hg,hgm,hgp,hg1,hg1',_⟩ := dilute hC hC₀ hC₁ hp hb' hε
  have hg1'' : pn 1 g ≤ 1-m := hg1'.trans (by
    apply (div_le_iff₀ hD).mpr
    have hh : b' * (U₁+1) = (1-m)*Δ := by dsimp [b']; field_simp
    nlinarith)
  have hh : m ≤ optimalConstant (dual g) 1 := by
    have ho := selfOpt hg hg1 hg1''
    have hden : 0 < 1+(1-m) := by linarith
    exact (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (1-m)]) |>.trans ((div_le_iff₀ hden).mpr ho)
  by_cases hfg : 0 ≤ ⟪f,g⟫_ℝ
  · exact pathIVT p ε m hp.le hf hg hfm hgm hfp hgp hfg hl hh
  · have hfgn : 0 ≤ ⟪f,(-1 : ℝ) • g⟫_ℝ := by
      rw [neg_one_smul,inner_neg_right]
      exact neg_nonneg.mpr (le_of_not_ge hfg)
    refine pathIVT p ε m hp.le hf (g := (-1 : ℝ) • g) ?_ hfm (pm_smul p _ hgm) hfp ?_ hfgn hl ?_
    · rw [neg_one_smul,norm_neg,hg]
    · rw [pn_smul,abs_neg,abs_one,one_mul]
      exact hgp
    · rw [dual_smul,opt_smul,abs_neg,abs_one,one_mul]
      exact hh
end OMA.S_mo_228946

theorem OMA.solution : type_of% @OMA.S_mo_228946.main := by
  intro T hT p hp hpp
  by_cases he : p = 1
  · subst p
    rw [if_pos rfl]
    constructor
    · rintro r ⟨S,hs,_,rfl⟩
      exact hs.le
    · intro r hr
      exact hr ⟨T,rfl,rfl,rfl⟩
  · rw [if_neg he]
    constructor
    · rintro r ⟨S,_,hs,rfl⟩
      rw [← hs]
      exact opt_le S p
    · intro r hr
      by_contra! hlt
      have hN : 0 < ‖T‖ := (opt_nonneg T 1).trans_lt hT
      let m := optimalConstant T 1 / ‖T‖
      have hm : 0 < m := div_pos (opt_pos T hN) hN
      have hm' : m < 1 := (div_lt_one hN).mpr hT
      let ε := (‖T‖-r)/(4*(|r|+1))
      have hε : 0 < ε := by dsimp [ε]; positivity
      obtain ⟨z,hz,hzp,hzpn,hzm⟩ := realize p m ε (lt_of_le_of_ne hp (Ne.symm he)) hm hm' hε
      let S := ‖T‖ • dual z
      have hs1 : optimalConstant S 1 = optimalConstant T 1 := by
        rw [opt_smul,abs_of_nonneg hN.le,hzm]
        dsimp [m]
        field_simp
      have hsN : ‖S‖ = ‖T‖ := by
        change ‖(‖T‖ : ℝ) • dual z‖ = ‖T‖
        rw [← dual_smul,norm_dual,norm_smul,hz,mul_one,Real.norm_eq_abs,abs_of_nonneg hN.le]
      have hur := hr (show optimalConstant S p ∈ _ from ⟨S,hs1,hsN,rfl⟩)
      have htest := opt_spec S p z hzp
      have hSz : |S z| = ‖T‖ := by
        change |‖T‖ * ⟪z,z⟫_ℝ| = _
        rw [real_inner_self_eq_norm_sq]
        change |‖T‖ * ‖z‖^2| = _
        simp [hz,abs_of_nonneg hN.le]
      rw [hSz,hz] at htest
      have hh : ‖T‖ ≤ r * (1+pn p z) := htest.trans
        (mul_le_mul_of_nonneg_right hur (add_nonneg zero_le_one (pn_nonneg p z)))
      have hr0 : 0 ≤ r := (opt_nonneg S p).trans hur
      have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hzpn 1) hr0)
      have hεe : ε * (4*(|r|+1)) = ‖T‖-r := by dsimp [ε]; field_simp
      rw [abs_of_nonneg hr0] at hεe
      nlinarith
