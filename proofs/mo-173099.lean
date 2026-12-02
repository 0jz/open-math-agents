import OMAStatements.S_mo_173099
import Mathlib

namespace OMA.W215

open OMA.S_mo_173099

noncomputable def hh (κ : ℝ) (t : ℝ) : ℝ := Real.exp (κ * Real.cos t)

lemma hh_cont (κ : ℝ) : Continuous (hh κ) := by unfold hh; fun_prop

lemma hh_pos (κ t : ℝ) : 0 < hh κ t := Real.exp_pos _

lemma hh_per (κ : ℝ) : Function.Periodic (hh κ) (2 * Real.pi) := by
  intro t
  simp [hh]

lemma twopi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

lemma J_pos (κ : ℝ) : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), hh κ t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((hh_cont κ).intervalIntegrable _ _)
    (fun x _ => hh_pos κ x) twopi_pos

lemma B_eq (κ : ℝ) : besselI0 κ = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), hh κ t := rfl

lemma B_pos (κ : ℝ) : 0 < besselI0 κ := by
  rw [B_eq]
  exact mul_pos (inv_pos.2 twopi_pos) (J_pos κ)

noncomputable def F (κ : ℝ) (x : ℝ) : ℝ := (besselI0 κ)⁻¹ * ∫ t in (0 : ℝ)..x, hh κ t

lemma F_deriv (κ x : ℝ) : HasDerivAt (F κ) ((besselI0 κ)⁻¹ * hh κ x) x :=
  (((hh_cont κ).integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul _

lemma F_diff (κ : ℝ) : Differentiable ℝ (F κ) := fun x => (F_deriv κ x).differentiableAt

lemma F_dpos (κ x : ℝ) : 0 < (besselI0 κ)⁻¹ * hh κ x :=
  mul_pos (inv_pos.2 (B_pos κ)) (hh_pos κ x)

lemma F_mono (κ : ℝ) : StrictMono (F κ) :=
  strictMono_of_deriv_pos (fun x => by rw [(F_deriv κ x).deriv]; exact F_dpos κ x)

lemma F_shift (κ x : ℝ) : F κ (x + 2 * Real.pi) = F κ x + 2 * Real.pi := by
  unfold F
  have h1 : ∫ t in (0 : ℝ)..(x + 2 * Real.pi), hh κ t =
      (∫ t in (0 : ℝ)..x, hh κ t) + ∫ t in x..(x + 2 * Real.pi), hh κ t :=
    (intervalIntegral.integral_add_adjacent_intervals ((hh_cont κ).intervalIntegrable _ _)
      ((hh_cont κ).intervalIntegrable _ _)).symm
  have h2 : ∫ t in x..(x + 2 * Real.pi), hh κ t = ∫ t in (0 : ℝ)..(0 + 2 * Real.pi), hh κ t :=
    (hh_per κ).intervalIntegral_add_eq x 0
  rw [zero_add] at h2
  rw [h1, h2, mul_add]
  congr 1
  rw [B_eq]
  have hJ := (J_pos κ).ne'
  have hp := twopi_pos.ne'
  field_simp

lemma hh_lower (κ x : ℝ) : Real.exp (-|κ|) ≤ hh κ x := by
  unfold hh
  apply Real.exp_le_exp.2
  have h1 : |κ * Real.cos x| ≤ |κ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
  linarith [neg_abs_le (κ * Real.cos x)]

lemma F_surj (κ : ℝ) : Function.Surjective (F κ) := by
  set m : ℝ := (besselI0 κ)⁻¹ * Real.exp (-|κ|) with hm
  have hmpos : 0 < m := mul_pos (inv_pos.2 (B_pos κ)) (Real.exp_pos _)
  have hmon : Monotone (fun x => F κ x - m * x) := by
    apply monotone_of_deriv_nonneg
    · exact (F_diff κ).sub ((differentiable_id).const_mul m)
    · intro x
      have hd : HasDerivAt (fun x => F κ x - m * x) ((besselI0 κ)⁻¹ * hh κ x - m * 1) x :=
        (F_deriv κ x).sub ((hasDerivAt_id x).const_mul m)
      rw [hd.deriv]
      have := mul_le_mul_of_nonneg_left (hh_lower κ x) (inv_pos.2 (B_pos κ)).le
      linarith
  have hF0 : F κ 0 = 0 := by simp [F]
  apply (F_diff κ).continuous.surjective
  · apply Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun x => m * x)
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      have := hmon hx
      simp only [hF0] at this
      linarith
    · exact Filter.Tendsto.const_mul_atTop hmpos Filter.tendsto_id
  · apply Filter.tendsto_atBot_mono' Filter.atBot (f₁ := fun x => m * x)
    · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
      have := hmon hx
      simp only [hF0] at this
      linarith
    · exact Filter.Tendsto.const_mul_atBot hmpos Filter.tendsto_id

noncomputable def e1 : ℝ ≃o ℝ := (F_mono 1).orderIsoOfSurjective (F 1) (F_surj 1)

lemma e1_apply (y : ℝ) : e1 y = F 1 y := rfl

noncomputable def T (κ : ℝ) (x : ℝ) : ℝ := e1.symm (F κ x)

lemma FT (κ x : ℝ) : F 1 (T κ x) = F κ x := by
  unfold T
  rw [← e1_apply, OrderIso.apply_symm_apply]

lemma T_deriv (κ x : ℝ) :
    HasDerivAt (T κ) (((besselI0 1)⁻¹ * hh 1 (T κ x))⁻¹ * ((besselI0 κ)⁻¹ * hh κ x)) x := by
  have h1 : HasDerivAt e1.symm (((besselI0 1)⁻¹ * hh 1 (e1.symm (F κ x)))⁻¹) (F κ x) := by
    apply HasDerivAt.of_local_left_inverse (f := F 1)
    · exact e1.symm.continuous.continuousAt
    · exact F_deriv 1 _
    · exact (F_dpos 1 _).ne'
    · exact Filter.Eventually.of_forall (fun y => by rw [← e1_apply, OrderIso.apply_symm_apply])
  exact h1.comp x (F_deriv κ x)

lemma T_shift (κ x : ℝ) : T κ (x + 2 * Real.pi) = T κ x + 2 * Real.pi := by
  apply (F_mono 1).injective
  rw [FT, F_shift, F_shift, FT]

lemma T_inj (κ : ℝ) : Function.Injective (T κ) := by
  intro x y h
  unfold T at h
  exact (F_mono κ).injective (e1.symm.injective h)

lemma T_surj (κ : ℝ) : Function.Surjective (T κ) := by
  intro t
  obtain ⟨x, hx⟩ := F_surj κ (F 1 t)
  refine ⟨x, ?_⟩
  apply (F_mono 1).injective
  rw [FT, hx]

lemma T_zshift (κ x : ℝ) (n : ℤ) : T κ (x + n • (2 * Real.pi)) = T κ x + n • (2 * Real.pi) := by
  have hper : Function.Periodic (fun x => T κ x - x) (2 * Real.pi) := by
    intro x
    show T κ (x + 2 * Real.pi) - (x + 2 * Real.pi) = T κ x - x
    rw [T_shift]; ring
  have h2 : T κ (x + n • (2 * Real.pi)) - (x + n • (2 * Real.pi)) = T κ x - x := (hper.zsmul n) x
  linarith

lemma Tper (κ : ℝ) : Function.Periodic (fun x => ((T κ x : ℝ) : AddCircle (2 * Real.pi)))
    (2 * Real.pi) := by
  intro x
  show ((T κ (x + 2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = _
  rw [T_shift, AddCircle.coe_add_period]

lemma coe_eq {a b : ℝ} (h : (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi))) :
    ∃ n : ℤ, b = a + n • (2 * Real.pi) := by
  have h' := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (2 * Real.pi))).1 h
  rw [AddSubgroup.mem_zmultiples_iff] at h'
  obtain ⟨n, hn⟩ := h'
  exact ⟨n, by linarith⟩

lemma coe_eq' (a : ℝ) (n : ℤ) :
    ((a + n • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = (a : AddCircle (2 * Real.pi)) := by
  symm
  apply (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (2 * Real.pi))).2
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨n, by ring⟩

end OMA.W215

open OMA.S_mo_173099 OMA.W215 in
theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ _
  refine ⟨T κ, fun x => (T_deriv κ x).differentiableAt, ⟨(Tper κ).lift, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro a b
    induction a using QuotientAddGroup.induction_on with | _ x => ?_
    induction b using QuotientAddGroup.induction_on with | _ y => ?_
    intro h
    have h' : ((T κ x : ℝ) : AddCircle (2 * Real.pi)) = ((T κ y : ℝ) : AddCircle (2 * Real.pi)) := h
    obtain ⟨n, hn⟩ := coe_eq h'
    rw [← T_zshift] at hn
    have := T_inj κ hn
    rw [this]
    exact (coe_eq' x n).symm
  · intro b
    induction b using QuotientAddGroup.induction_on with | _ y => ?_
    obtain ⟨x, hx⟩ := T_surj κ y
    refine ⟨(x : AddCircle (2 * Real.pi)), ?_⟩
    show ((T κ x : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [hx]
  · intro x
    rfl
  · intro x
    rw [(T_deriv κ x).deriv]
    have hp := F_dpos 1 (T κ x)
    have hq := F_dpos κ x
    rw [abs_of_pos (mul_pos (inv_pos.2 hp) hq)]
    have e : Real.exp (Real.cos (T κ x)) = hh 1 (T κ x) := by simp [hh]
    rw [e]
    have hne := hp.ne'
    have h3 : (besselI0 1)⁻¹ * (((besselI0 1)⁻¹ * hh 1 (T κ x))⁻¹ * ((besselI0 κ)⁻¹ * hh κ x)) *
        hh 1 (T κ x) = ((besselI0 1)⁻¹ * hh 1 (T κ x)) * ((besselI0 1)⁻¹ * hh 1 (T κ x))⁻¹ *
        ((besselI0 κ)⁻¹ * hh κ x) := by ring
    rw [h3, mul_inv_cancel₀ hne, one_mul]
    rfl
