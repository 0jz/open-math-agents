import OMAStatements.S_mo_185382

open Set MeasureTheory
open scoped ContDiff Interval
namespace OMA.S_mo_185382

noncomputable def e1 : Eucl 1 ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

lemma lap_comp_e1 (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (x : Eucl 1) :
    Laplacian.laplacian (f ∘ e1) x = deriv (deriv f) (e1 x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    ((OrthonormalBasis.singleton (Fin 1) ℝ).map e1.symm)]
  change (∑ i : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  change iteratedFDeriv ℝ 2 (f ∘ e1.toContinuousLinearEquiv.toContinuousLinearMap) x _ = _
  rw [e1.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by norm_num : (2 : ℕ) ≤ (2 : WithTop ℕ∞))]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply,
    OrthonormalBasis.singleton_apply]
  have h : (fun i : Fin 2 => e1.toContinuousLinearEquiv.toContinuousLinearMap (![e1.symm 1, e1.symm 1] i)) = fun _ => 1 := by
    funext i
    fin_cases i <;> exact e1.apply_symm_apply 1
  rw [h]
  change iteratedFDeriv ℝ 2 f (e1 x) (fun _ => 1) = _
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]

noncomputable def dom1 : Set (Eucl 1) := e1 ⁻¹' Ioo 0 1

lemma close_dom1 : closure dom1 = e1 ⁻¹' Icc 0 1 := by
  change closure (e1.toHomeomorph ⁻¹' Ioo 0 1) = e1.toHomeomorph ⁻¹' Icc 0 1
  rw [← e1.toHomeomorph.preimage_closure, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]

lemma basic_dom1 : IsOpen dom1 ∧ IsConnected dom1 ∧ Bornology.IsBounded dom1 := by
  have heq : dom1 = e1.symm '' Ioo 0 1 := by ext x; simp [dom1, LinearIsometryEquiv.symm_apply_eq]
  refine ⟨isOpen_Ioo.preimage e1.continuous, ?_, ?_⟩
  · rw [heq]
    exact (isConnected_Ioo (by norm_num)).image _ e1.symm.continuous.continuousOn
  · rw [heq]
    exact e1.symm.isometry.lipschitz.isBounded_image (Metric.isBounded_Ioo 0 1)

lemma unique_dom1 : UniqueDiffOn ℝ (closure dom1) := by
  apply uniqueDiffOn_convex
  · rw [close_dom1]
    exact (convex_Icc 0 1).linear_preimage e1.toLinearEquiv.toLinearMap
  · exact basic_dom1.2.1.nonempty.mono (interior_maximal subset_closure basic_dom1.1)

lemma end_dom1 {x : Eucl 1} (hx : x ∈ frontier dom1) : e1 x = 0 ∨ e1 x = 1 := by
  rw [frontier, basic_dom1.1.interior_eq, close_dom1] at hx
  change e1 x ∈ Icc 0 1 ∧ e1 x ∉ Ioo 0 1 at hx
  rcases hx with ⟨⟨ha,hb⟩, hc⟩
  by_contra! h
  exact hc ⟨lt_of_le_of_ne ha (Ne.symm h.1), lt_of_le_of_ne hb h.2⟩

noncomputable def rho1 (x : Eucl 1) := e1 x * (e1 x - 1)
noncomputable def nu1 (x : Eucl 1) := ‖gradient rho1 x‖⁻¹ • gradient rho1 x

lemma normal_dom1 : SmoothOutwardNormal dom1 nu1 := by
  intro x hx
  have hl : ContDiff ℝ ∞ (fun y : Eucl 1 => e1 y) := e1.toContinuousLinearEquiv.contDiff
  have h := e1.toContinuousLinearEquiv.hasFDerivAt (x := x)
  have hder := h.mul (h.sub_const 1)
  refine ⟨1, rho1, zero_lt_one, (show ContDiff ℝ ∞ rho1 by unfold rho1; fun_prop).contDiffOn,
    ?_, ?_, ?_, rfl⟩
  · rcases end_dom1 hx with hh | hh <;> simp [rho1, hh]
  · intro hg
    have hf : fderiv ℝ rho1 x = 0 := by
      rw [← toDual_gradient, hg, map_zero]
    have hz := congrArg (fun L : Eucl 1 →L[ℝ] ℝ => L (e1.symm 1)) (hder.fderiv.symm.trans hf)
    change e1 x * e1 (e1.symm 1) + (e1 x - 1) * e1 (e1.symm 1) = 0 at hz
    rcases end_dom1 hx with hh | hh <;> norm_num [hh] at hz
  · ext y
    have hy : rho1 y < 0 ↔ 0 < e1 y ∧ e1 y < 1 := by
      rw [rho1, mul_neg_iff]
      constructor
      · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> constructor <;> linarith
      · rintro ⟨a,b⟩
        exact Or.inl ⟨a, sub_neg.mpr b⟩
    simp only [mem_inter_iff, mem_ofPred_eq, hy]
    change (0 < e1 y ∧ e1 y < 1) ∧ _ ↔ _
    exact and_comm

lemma integral_dom1 (g : ℝ → ℝ) : (∫ x in dom1, g (e1 x)) = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact e1.measurePreserving.setIntegral_preimage_emb e1.toHomeomorph.measurableEmbedding g (Ioo 0 1)

lemma neumann_comp_dom1 (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (h0 : HasDerivAt f 0 0) (h1 : HasDerivAt f 0 1) : f ∘ e1 ∈ neumannClass dom1 nu1 := by
  refine ⟨(hf.comp e1.toContinuousLinearEquiv.contDiff).contDiffOn, ?_⟩
  intro x hx
  have hd : HasDerivAt f 0 (e1 x) := by rcases end_dom1 hx with h | h <;> rwa [h]
  have hD := hd.hasFDerivAt.comp x e1.toContinuousLinearEquiv.hasFDerivAt
  change fderivWithin ℝ (f ∘ e1) (closure dom1) x (nu1 x) = 0
  rw [hD.hasFDerivWithinAt.fderivWithin (unique_dom1 x (frontier_subset_closure hx))]
  simp

lemma small_dom1 (v : Eucl 1 → ℝ) (hv : ContDiff ℝ 2 v) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ cOneNorm dom1 (t • v) < δ := by
  have hK : IsCompact (closure dom1) := basic_dom1.2.2.isCompact_closure
  have hn := basic_dom1.2.1.nonempty.mono (subset_closure (s := dom1))
  have hf : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
  obtain ⟨a, ha⟩ := (hK.image hv.continuous.norm).bddAbove
  obtain ⟨b, hb⟩ := (hK.image hf.norm).bddAbove
  let C := max a 0 + max b 0 + 1
  have hC : 0 < C := by unfold C; positivity
  let t := δ / C
  have ht : 0 < t := div_pos hδ hC
  refine ⟨t, ht, ?_⟩
  have hA : sSup ((fun x => ‖(t • v) x‖) '' closure dom1) ≤ t * max a 0 := by
    apply csSup_le (hn.image _)
    rintro _ ⟨x, hx, rfl⟩
    change ‖(t • v) x‖ ≤ _
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (le_trans (ha ⟨x, hx, rfl⟩) (le_max_left _ _)) ht.le
  have hB : sSup ((fun x => ‖fderivWithin ℝ (t • v) (closure dom1) x‖) '' closure dom1) ≤ t * max b 0 := by
    apply csSup_le (hn.image _)
    rintro _ ⟨x, hx, rfl⟩
    have hd := (hv.differentiable (by norm_num) x).hasFDerivAt.const_smul t
    change ‖fderivWithin ℝ (t • v) (closure dom1) x‖ ≤ _
    rw [hd.hasFDerivWithinAt.fderivWithin (unique_dom1 x hx), norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (le_trans (hb ⟨x, hx, rfl⟩) (le_max_left _ _)) ht.le
  have hEq : t * C = δ := div_mul_cancel₀ _ hC.ne'
  unfold cOneNorm
  unfold C at hEq
  nlinarith

noncomputable def w (x : ℝ) := 1 + (x * (1 - x)) ^ 2
noncomputable def wa (x : ℝ) := 2 * (x * (1 - x)) * (1 - 2 * x)
noncomputable def wb (x : ℝ) := 2 * (1 - 2 * x) ^ 2 - 4 * (x * (1 - x))
noncomputable def ff (t x : ℝ) := w x ^ 2 * (1 + t * w x)
noncomputable def fa (t x : ℝ) := (2 * w x + 3 * t * w x ^ 2) * wa x
noncomputable def fb (t x : ℝ) := (2 + 6 * t * w x) * wa x ^ 2 + (2 * w x + 3 * t * w x ^ 2) * wb x

lemma wpos (x : ℝ) : 0 < w x := by unfold w; positivity
lemma ffpos {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 < ff t x := by
  have := wpos x
  unfold ff
  positivity

lemma ff_smooth (t : ℝ) : ContDiff ℝ 2 (ff t) := by unfold ff w; fun_prop

lemma wp_der (x : ℝ) : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
  have h := hasDerivAt_id x
  convert h.mul (h.const_sub 1) using 1 <;> try rfl
  change 1 - 2 * x = 1 * (1 - x) + x * (-1)
  ring

lemma wd (x : ℝ) : HasDerivAt w (wa x) x := by
  convert ((wp_der x).pow 2).const_add 1 using 1 <;> try rfl
  norm_num [wa]

lemma wad (x : ℝ) : HasDerivAt wa (wb x) x := by
  have h := hasDerivAt_id x
  have hq := (h.const_mul 2).const_sub 1
  convert ((wp_der x).const_mul 2).mul hq using 1 <;> try rfl
  simp [wb]
  ring

lemma ffd (t x : ℝ) : HasDerivAt (ff t) (fa t x) x := by
  have h := wd x
  convert (h.pow 2).mul ((h.const_mul t).const_add 1) using 1 <;> try rfl
  norm_num [fa, Pi.pow_apply]
  ring

lemma fad (t x : ℝ) : HasDerivAt (fa t) (fb t x) x := by
  have h := wd x
  convert ((h.const_mul 2).add ((h.pow 2).const_mul (3 * t))).mul (wad x) using 1 <;> try rfl
  norm_num [fb, Pi.add_apply, Pi.pow_apply]
  ring

lemma ffdd (t x : ℝ) : deriv (deriv (ff t)) x = fb t x := by
  have he : deriv (ff t) = fa t := funext fun y => (ffd t y).deriv
  rw [he, (fad t x).deriv]

noncomputable def jint (t x : ℝ) := ff t x * (fb 0 x / ff 0 x) + ff 0 x * (fb t x / ff t x)
noncomputable def jpos (t x : ℝ) := t ^ 2 * w x ^ 2 * wa x ^ 2 * (1 + 2 * t * w x) / (1 + t * w x) ^ 2
noncomputable def jprim (t x : ℝ) := (2 + t * w x) * (2 * w x * wa x) + t * w x ^ 2 * wa x / (1 + t * w x)

lemma jprim_deriv (t x : ℝ) (ht : 0 ≤ t) : HasDerivAt (jprim t) (jint t x + jpos t x) x := by
  have h := wd x
  have hp := wpos x
  have hd : 0 < 1 + t * w x := by positivity
  have hl := ((h.const_mul t).const_add 2).mul ((h.const_mul 2).mul (wad x))
  have hr := (((h.pow 2).const_mul t).mul (wad x)).div ((h.const_mul t).const_add 1) hd.ne'
  convert hl.add hr using 1 <;> try rfl
  norm_num [jint, jpos, ff, fb, Pi.pow_apply, Pi.mul_apply]
  field_simp [hp.ne', hd.ne']; ring

lemma jint_neg (t : ℝ) (ht : 0 < t) : (∫ x in (0 : ℝ)..1, jint t x) < 0 := by
  have hff (s : ℝ) : Continuous (ff s) := (ff_smooth s).continuous
  have hfb (s : ℝ) : Continuous (fb s) := by unfold fb wa wb w; fun_prop
  have hj : Continuous (jint t) :=
    ((hff t).mul ((hfb 0).div (hff 0) fun x => (ffpos le_rfl x).ne')).add
      ((hff 0).mul ((hfb t).div (hff t) fun x => (ffpos ht.le x).ne'))
  have hN : Continuous (jpos t) := by
    unfold jpos
    apply Continuous.div
    · unfold w wa; fun_prop
    · unfold w; fun_prop
    · intro x
      have := wpos x
      positivity
  have hi : (∫ x in (0 : ℝ)..1, jint t x + jpos t x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => jprim_deriv t x ht.le) ((hj.add hN).intervalIntegrable 0 1)]
    simp [jprim, wa]
  refine lt_of_lt_of_eq ?_ hi
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) hj.continuousOn (hj.add hN).continuousOn
  · intro x _
    have := wpos x
    have hn : 0 ≤ jpos t x := by unfold jpos; positivity
    change jint t x ≤ jint t x + jpos t x
    linarith
  · refine ⟨1/4, by norm_num, ?_⟩
    have hn : 0 < jpos t (1/4) := by
      unfold jpos w wa
      norm_num
      positivity
    change jint t (1/4) < jint t (1/4) + jpos t (1/4)
    linarith

lemma ff_neumann (t : ℝ) : ff t ∘ e1 ∈ neumannClass dom1 nu1 := by
  apply neumann_comp_dom1 _ (ff_smooth t)
  · simpa [fa, wa] using ffd t 0
  · simpa [fa, wa] using ffd t 1

end OMA.S_mo_185382

open OMA.S_mo_185382 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185382.main) := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := h 1 (by norm_num) dom1 basic_dom1.1 basic_dom1.2.1 basic_dom1.2.2
    nu1 normal_dom1 (ff 0 ∘ e1) (ff_neumann 0) (fun x _ => ffpos le_rfl (e1 x))
  let v : Eucl 1 → ℝ := fun x => w (e1 x) ^ 3
  have hv : ContDiff ℝ 2 v := by
    have he : ContDiff ℝ 2 (fun x : Eucl 1 => e1 x) := e1.toContinuousLinearEquiv.contDiff
    unfold v w
    fun_prop
  obtain ⟨t, ht, hsmall⟩ := small_dom1 v hv δ hδ
  have heq : (ff t ∘ e1) - (ff 0 ∘ e1) = t • v := by
    funext x
    change ff t (e1 x) - ff 0 (e1 x) = t * w (e1 x) ^ 3
    unfold ff
    ring
  have hge := hball (ff t ∘ e1) (ff_neumann t) (heq.symm ▸ hsmall)
  have heval (s : ℝ) (x : Eucl 1) : Laplacian.laplacian (ff s ∘ e1) x = fb s (e1 x) :=
    (lap_comp_e1 (ff s) (ff_smooth s) x).trans (ffdd s (e1 x))
  simp only [heval] at hge
  change 0 ≤ (∫ x in dom1, jint t (e1 x)) at hge
  rw [integral_dom1] at hge
  exact (not_lt_of_ge hge) (jint_neg t ht)