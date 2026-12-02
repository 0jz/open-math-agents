import OMAStatements.S_mo_182279

open MeasureTheory Set ContinuousLinearMap

namespace OMA.S_mo_182279

universe u v

abbrev W := lp (fun _ : ℝ => ℝ) 2
abbrev U := ULift.{u} W

noncomputable instance : InnerProductSpace ℝ U.{u} :=
  InnerProductSpace.induced (LinearIsometryEquiv.ulift ℝ W : U.{u} ≃ₗᵢ[ℝ] W)

noncomputable def inclEquiv : U.{u} ≃ₗᵢ[ℝ] U.{v} :=
  (LinearIsometryEquiv.ulift ℝ W).trans (LinearIsometryEquiv.ulift ℝ W).symm

noncomputable def incl : U.{u} →L[ℝ] U.{v} := inclEquiv.toLinearIsometry.toContinuousLinearMap

lemma hilbert_reflexive (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro F
  let D := InnerProductSpace.toDual ℝ E
  obtain ⟨x, hx⟩ := D.surjective (F.comp D.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro l
  obtain ⟨y, rfl⟩ := D.surjective l
  change D y x = F (D y)
  have h := DFunLike.congr_fun hx y
  change D x y = F (D y) at h
  simpa only [D, InnerProductSpace.toDual_apply_apply, real_inner_comm x y] using h

noncomputable def coord (t : ℝ) : U.{u} →L[ℝ] ℝ :=
  ((innerSL ℝ) (lp.single 2 t 1 : W)).comp
    (LinearIsometryEquiv.ulift ℝ W).toLinearIsometry.toContinuousLinearMap

@[simp] lemma coord_apply (t : ℝ) (x : U.{u}) : coord t x = x.down t := by
  change inner ℝ (lp.single 2 t 1) x.down = _
  rw [lp.inner_single_left]
  simp

lemma coord_bound (t : ℝ) : ‖coord.{u} t‖ ≤ 1 := by
  refine (coord t).opNorm_le_bound zero_le_one ?_
  intro x
  simpa only [coord_apply, one_mul, ULift.norm_down] using
    lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x.down t

noncomputable def q (t : ℝ) : U.{u} →L[ℝ] ℝ := coord 0 + coord t

noncomputable def innerForm : U.{u} →L[ℝ] U.{u} →L[ℝ] ℝ := innerSL ℝ

noncomputable def form (t : ℝ) : U.{u} →L[ℝ] U.{u} →L[ℝ] ℝ :=
  innerForm.{u} + (q.{u} t).smulRight (q.{u} t)

lemma form_eval (t : ℝ) (x y : U.{u}) :
    form t x y = inner ℝ x y + (x.down 0 + x.down t) * (y.down 0 + y.down t) := by
  simp [form, innerForm, q, smul_eq_mul, mul_add] <;> rfl

lemma form_bound (t : ℝ) : ‖form.{u} t‖ ≤ 5 := by
  have hq : ‖q.{u} t‖ ≤ 2 := by
    calc
      ‖q.{u} t‖ ≤ ‖coord.{u} 0‖ + ‖coord.{u} t‖ := norm_add_le ..
      _ ≤ 2 := by linarith [coord_bound.{u} 0, coord_bound.{u} t]
  let L := q.{u} t
  have hsm : ‖L.smulRight L‖ ≤ ‖L‖ * ‖L‖ := by
    refine (L.smulRight L).opNorm_le_bound (mul_nonneg (norm_nonneg L) (norm_nonneg L)) ?_
    intro x
    calc
      ‖L.smulRight L x‖ = ‖L x‖ * ‖L‖ := by rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      _ ≤ (‖L‖ * ‖x‖) * ‖L‖ := mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg L)
      _ = (‖L‖ * ‖L‖) * ‖x‖ := by ring
  have hi : ‖innerForm.{u}‖ ≤ 1 := norm_innerSL_le ℝ (E := U.{u})
  calc
    ‖form.{u} t‖ ≤ ‖innerForm.{u}‖ + ‖L.smulRight L‖ := norm_add_le innerForm.{u} (L.smulRight L)
    _ ≤ 1 + ‖q.{u} t‖ * ‖q.{u} t‖ := add_le_add hi hsm
    _ ≤ 5 := by nlinarith [norm_nonneg (q.{u} t)]

lemma form_coercive (t : ℝ) (x : U.{u}) : ‖x‖ ^ 2 ≤ form t x x := by
  rw [form_eval, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (x.down 0 + x.down t)]

lemma ae_coord_zero (x : W) (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ t ∂μ, x t = 0 := by
  have hs := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.property
  have hc : {t : ℝ | x t ≠ 0}.Countable := by
    simpa [Function.support] using hs.countable_support
  exact ae_iff.mpr (hc.measure_zero μ)

lemma weak_const {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (i : V →L[ℝ] H) (w : V) :
    HasWeakTimeDerivative 1 i (fun _ => w) (fun _ => 0) := by
  intro v φ
  have h0 : φ 0 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    have hm : (0 : ℝ) ∈ Ioo 0 1 := φ.tsupport_subset hh
    exact (lt_irrefl (0 : ℝ)) hm.1
  have h1 : φ 1 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    have hm : (1 : ℝ) ∈ Ioo 0 1 := φ.tsupport_subset hh
    exact (lt_irrefl (1 : ℝ)) hm.2
  have hc : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hint := intervalIntegral.integral_deriv_eq_sub
    (a := 0) (b := 1) (fun x _ => hc.differentiable (by simp) x)
    ((hc.continuous_deriv (by simp)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, h0, h1, sub_zero] at hint
  have hs : (∫ t in Ioo (0 : ℝ) 1, deriv (φ : ℝ → ℝ) t) = 0 := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact hint
  simp [integral_mul_const, hs]

lemma counterexample
    (h : ∀ (a : ℝ → U.{u} →L[ℝ] U.{u} →L[ℝ] ℝ) (w : ℝ → U.{u})
        (ut f : ℝ → U.{u} →L[ℝ] ℝ),
      let μ := volume.restrict (Icc (0 : ℝ) 1)
      let ν := volume.restrict (Ioo (0 : ℝ) 1)
      (∀ x y, AEMeasurable (fun t => a t x y) μ) →
      (∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M) →
      (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, c * ‖x‖ ^ 2 ≤ a t x x) →
      MemLp w 2 ν → MemLp ut 2 ν → MemLp f 2 ν →
      HasWeakTimeDerivative 1 incl.{u,v} w ut →
      (∀ x, ∀ᵐ t ∂μ, ut t x + a t (w t) x = f t x) →
      (∀ᵐ t ∂μ, ∀ x, ut t x + a t (w t) x = f t x)) : False := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let w : U.{u} := ULift.up (lp.single 2 0 1)
  let f : U.{u} →L[ℝ] ℝ := (innerSL ℝ) w + coord 0
  have hw0 : w.down 0 = 1 := by simp [w]
  have hm (x y : U.{u}) : AEMeasurable (fun t => form t x y) μ := by
    have hk : AEMeasurable (fun _ : ℝ => inner ℝ x y + x.down 0 * y.down 0) μ := aemeasurable_const
    refine hk.congr ?_
    filter_upwards [ae_coord_zero x.down μ, ae_coord_zero y.down μ] with t hx hy
    simp [form_eval, hx, hy]
  have hf (x : U.{u}) : ∀ᵐ t ∂μ, (0 : U.{u} →L[ℝ] ℝ) x + form t w x = f x := by
    filter_upwards [ae_coord_zero w.down μ, ae_coord_zero x.down μ] with t hw hx
    simp [form_eval, f, hw, hx, hw0, innerSL_apply_apply]
  have hh := h form (fun _ => w) (fun _ => 0) (fun _ => f) hm
    ⟨5, by norm_num, fun t _ => form_bound t⟩
    ⟨1, by norm_num, by simpa only [one_mul] using fun t (_ : t ∈ Icc (0 : ℝ) 1) x => form_coercive t x⟩
    (memLp_const w) (memLp_const (0 : U.{u} →L[ℝ] ℝ)) (memLp_const f) (weak_const incl w) hf
  have he : ∀ᵐ t ∂μ, False := by
    filter_upwards [hh, ae_coord_zero w.down μ] with t ht hw
    have ht0 : t ≠ 0 := by
      intro heq
      subst t
      rw [hw0] at hw
      exact one_ne_zero hw
    let x : U.{u} := ULift.up (lp.single 2 t 1)
    have hx0 : x.down 0 = 0 := by simp [x, lp.single_apply, Ne.symm ht0]
    have hxt : x.down t = 1 := by simp [x]
    have hv := ht x
    simp [form_eval, f, hw0, hw, hx0, hxt, innerSL_apply_apply] at hv
  have hz : μ univ = 0 := by simpa using (ae_iff.mp he)
  norm_num [μ, Measure.restrict_apply, Real.volume_Icc] at hz

end OMA.S_mo_182279

open OMA.S_mo_182279

theorem OMA.solution : type_of% @OMA.S_mo_182279.main := by
  intro h
  refine counterexample ?_
  exact @h 1 (by norm_num) _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance incl
    (hilbert_reflexive _) inclEquiv.injective inclEquiv.surjective.denseRange
