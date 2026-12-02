import OMAStatements.S_mo_180380

open Set MeasureTheory
namespace OMA.Dyson
abbrev Curves (T : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0 : ℝ) T, E)

noncomputable def extCurve {T : ℝ} {E : Type*} [TopologicalSpace E] (hT : 0 ≤ T) (u : Curves T E) (t : ℝ) : E := u (projIcc 0 T hT t)

lemma ext_at {T : ℝ} {E : Type*} [TopologicalSpace E] (hT : 0 ≤ T) (u : Curves T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    extCurve hT u t = u ⟨t, ht⟩ := by rw [extCurve, projIcc_of_mem hT ht]

lemma ext_cont {T : ℝ} {E : Type*} [TopologicalSpace E] (hT : 0 ≤ T) (u : Curves T E) : Continuous (extCurve hT u) :=
  u.continuous.comp continuous_projIcc

lemma inverse_line {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (w : Rˣ) (W : R) :
    HasDerivAt (fun r : ℝ => Ring.inverse ((w : R) + r • (-W))) (↑w⁻¹ * W * ↑w⁻¹) 0 := by
  let l : ℝ → R := fun r => ↑w + r • (-W)
  let D : R →L[ℝ] R := -((ContinuousLinearMap.mulLeftRight ℝ R) ↑w⁻¹) ↑w⁻¹
  have hline : HasDerivAt l (-W) 0 := by
    simpa [l] using (((hasDerivAt_id (0 : ℝ)).smul_const (-W)).const_add (↑w : R))
  have hi : HasFDerivAt (Ring.inverse : R → R) D (l 0) := by
    simpa [l, D] using hasFDerivAt_ringInverse (𝕜 := ℝ) (R := R) w
  have hh := hi.comp_hasDerivAt (0 : ℝ) hline
  simpa [l, D, Function.comp_def, ContinuousLinearMap.mulLeftRight_apply] using hh

lemma map_param {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {f : ℝ → X} {z : X} (h : HasDerivAt f z 0) : HasDerivAt (fun r => L (f r)) (L z) 0 :=
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ}
abbrev EE (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Curves T E →L[ℝ] Curves T E

noncomputable def vol (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) : EE T E :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), extCurve hT F s (extCurve hT u s),
        (continuous_iff_continuousAt.mpr fun t =>
          (((ext_cont hT F).clm_apply (ext_cont hT u)).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt).comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext t
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, extCurve, map_add]
        exact intervalIntegral.integral_add
          (((ext_cont hT F).clm_apply (ext_cont hT u)).intervalIntegrable _ _)
          (((ext_cont hT F).clm_apply (ext_cont hT v)).intervalIntegrable _ _)
      map_smul' := by
        intro r u
        ext t
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, extCurve, map_smul, RingHom.id_apply]
        exact intervalIntegral.integral_smul r _ }
    (‖F‖ * T) (by
      intro u
      refine (ContinuousMap.norm_le _ (C := ‖F‖ * T * ‖u‖) (mul_nonneg (mul_nonneg (norm_nonneg F) hT) (norm_nonneg u))).2 ?_
      intro t
      change ‖∫ s in (0 : ℝ)..(t : ℝ), extCurve hT F s (extCurve hT u s)‖ ≤ (‖F‖ * T) * ‖u‖
      calc
        _ ≤ (‖F‖ * ‖u‖) * |(t : ℝ) - 0| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro s hs
          exact (ContinuousLinearMap.le_opNorm _ _).trans <|
            mul_le_mul (ContinuousMap.norm_coe_le_norm F _) (ContinuousMap.norm_coe_le_norm u _) (norm_nonneg _) (norm_nonneg F)
        _ ≤ _ := by
          rw [sub_zero, abs_of_nonneg t.property.1, mul_right_comm ‖F‖ T]
          exact mul_le_mul_of_nonneg_left t.property.2 (mul_nonneg (norm_nonneg F) (norm_nonneg u)))

@[simp] lemma vol_apply (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (u : Curves T E) (t : Icc (0 : ℝ) T) :
    vol hT F u t = ∫ s in (0 : ℝ)..(t : ℝ), extCurve hT F s (extCurve hT u s) := rfl

lemma vol_affine (hT : 0 ≤ T) (F G : Curves T (E →L[ℝ] E)) (r : ℝ) :
    vol hT (F + r • G) = vol hT F + r • vol hT G := by
  ext u t
  simp only [vol_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, extCurve]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_smul]
  · exact ((ext_cont hT F).clm_apply (ext_cont hT u)).intervalIntegrable _ _
  · exact (((ext_cont hT G).clm_apply (ext_cont hT u)).const_smul r).intervalIntegrable _ _

lemma vol_pow (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (u : Curves T E) (k : ℕ) (t : Icc (0 : ℝ) T) :
    ‖((vol hT F ^ k) u) t‖ ≤ (‖F‖ ^ k / k.factorial * ‖u‖) * (t : ℝ) ^ k := by
  induction k generalizing t with
  | zero => simpa using ContinuousMap.norm_coe_le_norm u t
  | succ k IH =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, vol_apply]
    let c : ℝ := ‖F‖ * (‖F‖ ^ k / k.factorial * ‖u‖)
    have ht : 0 ≤ (t : ℝ) := t.property.1
    calc
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖extCurve hT F s (extCurve hT ((vol hT F ^ k) u) s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), c * s ^ k := by
        apply intervalIntegral.integral_mono_on ht
        · exact ((ext_cont hT F).clm_apply (ext_cont hT _)).norm.intervalIntegrable _ _
        · exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.property.2⟩
        rw [ext_at hT _ hs', ext_at hT _ hs']
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        dsimp only [c]
        rw [mul_assoc]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm F _) (IH ⟨s, hs'⟩) (norm_nonneg _) (norm_nonneg F)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ' ‖F‖]
        dsimp [c]
        have hk : (k.factorial : ℝ) ≠ 0 := by positivity
        have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp

lemma vol_unit (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) : IsUnit (1 - vol hT F) := by
  let V : EE T E := vol hT F
  have hp (k : ℕ) : ‖V ^ k‖ ≤ (‖F‖ * T) ^ k / k.factorial := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    refine (vol_pow hT F u k t).trans ?_
    calc
      _ ≤ (‖F‖ ^ k / k.factorial * ‖u‖) * T ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.property.1 t.property.2 _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖V ^ k‖ < 1 := by
    have hlim := (Real.summable_pow_div_factorial (‖F‖ * T)).tendsto_atTop_zero
    obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
    exact ⟨k, (hp k).trans_lt hk⟩
  obtain ⟨w, hw⟩ := isUnit_one_sub_of_norm_lt_one (R := EE T E) (x := V ^ k) hk
  let s := ∑ i ∈ Finset.range k, V ^ i
  have hl : (1 - V) * s = (w : EE T E) := (mul_neg_geom_sum V k).trans hw.symm
  have hr : s * (1 - V) = (w : EE T E) := (geom_sum_mul_neg V k).trans hw.symm
  refine ⟨⟨1 - V, s * ↑w⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hl, Units.mul_inv]
  · have hc : Commute (1 - V) (w : EE T E) := by
      calc
        (1 - V) * ↑w = (1 - V) * (s * (1 - V)) := by rw [hr]
        _ = ((1 - V) * s) * (1 - V) := (mul_assoc _ _ _).symm
        _ = ↑w * (1 - V) := by rw [hl]
    have hi := hc.units_inv_right
    calc
      (s * ↑w⁻¹) * (1 - V) = s * ((1 - V) * ↑w⁻¹) := by rw [mul_assoc, hi.eq]
      _ = 1 := by rw [← mul_assoc, hr, Units.mul_inv]

noncomputable def curve (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (p : Curves T E) : Curves T E :=
  Ring.inverse (1 - vol hT F) p

lemma curve_zero (hT : 0 ≤ T) (F G : Curves T (E →L[ℝ] E)) (p : Curves T E) :
    curve hT (F + (0 : ℝ) • G) p = curve hT F p := by
  have he : F + (0 : ℝ) • G = F := by
    ext t u
    change F t u + (0 : ℝ) • G t u = F t u
    rw [zero_smul, add_zero]
  exact congrArg (fun K => curve hT K p) he

lemma curve_eq (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (p : Curves T E) :
    curve hT F p = p + vol hT F (curve hT F p) := by
  obtain ⟨w, hw⟩ := vol_unit hT F
  have he : (1 - vol hT F) (curve hT F p) = p := by
    rw [curve, ← hw, Ring.inverse_unit]
    change (↑w * ↑w⁻¹ : EE T E) p = p
    rw [Units.mul_inv]; rfl
  exact sub_eq_iff_eq_add.mp he

lemma curve_diff (hT : 0 ≤ T) (F G : Curves T (E →L[ℝ] E)) (p : Curves T E) :
    HasDerivAt (fun r : ℝ => curve hT (F + r • G) p)
      (curve hT F (vol hT G (curve hT F p))) 0 := by
  let V : EE T E := vol hT F
  let W : EE T E := vol hT G
  obtain ⟨w, hw⟩ := vol_unit hT F
  have hfun (r : ℝ) : 1 - vol hT (F + r • G) = ↑w + r • (-W) := by
    rw [vol_affine, hw, smul_neg]
    change 1 - (V + r • W) = 1 - V + -(r • W)
    abel
  let L : EE T E →L[ℝ] Curves T E := ContinuousLinearMap.apply ℝ (Curves T E) p
  have hh := inverse_line (R := EE T E) w W
  have he := map_param (X := EE T E) (Y := Curves T E) L (by exact hh)
  simp only [curve, hfun, ← hw, Ring.inverse_unit]
  exact he

lemma curve_obs (hT : 0 ≤ T) (F G : Curves T (E →L[ℝ] E)) (p : Curves T E) (L : E →L[ℝ] ℝ) (t : Icc (0 : ℝ) T) :
    HasDerivAt (fun r : ℝ => L (curve hT (F + r • G) p t))
      (L (curve hT F (vol hT G (curve hT F p)) t)) 0 := by
  let LL : Curves T E →L[ℝ] ℝ := L.comp (ContinuousMap.evalCLM ℝ t)
  exact map_param (X := Curves T E) (Y := ℝ) LL (by exact curve_diff hT F G p)

lemma ftcWithin {f g : ℝ → E} (hg : Continuous g)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt f (g t) (Icc 0 T) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, g s) = f t - f 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
  · have hc : ContinuousOn f (Icc 0 T) := fun x hx => (hd x hx).continuousWithinAt
    exact hc.mono (Icc_subset_Icc_right ht.2)
  · intro x hx
    exact ((hd x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt
  · exact hg.intervalIntegrable _ _

lemma curve_time (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (p : Curves T E) {s : ℝ} (hs : s ∈ Icc 0 T) :
    extCurve hT (curve hT F p) s = extCurve hT p s + ∫ t in (0 : ℝ)..s, extCurve hT F t (extCurve hT (curve hT F p) t) := by
  calc
    _ = curve hT F p ⟨s, hs⟩ := ext_at hT _ hs
    _ = (p + vol hT F (curve hT F p)) ⟨s, hs⟩ := congrArg (fun u : Curves T E => u ⟨s, hs⟩) (curve_eq hT F p)
    _ = _ := by rw [ContinuousMap.add_apply, vol_apply, ext_at hT p hs]

lemma curve_start (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (p : Curves T E) :
    extCurve hT (curve hT F p) 0 = extCurve hT p 0 := by
  rw [curve_time hT F p ⟨le_rfl, hT⟩, intervalIntegral.integral_same, add_zero]

lemma curve_deriv (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (p : Curves T E) {t : ℝ} (ht : t ∈ Icc 0 T)
    {g : E} (hp : HasDerivWithinAt (extCurve hT p) g (Icc 0 T) t) :
    HasDerivWithinAt (extCurve hT (curve hT F p))
      (g + extCurve hT F t (extCurve hT (curve hT F p) t)) (Icc 0 T) t := by
  have hc := (ext_cont hT F).clm_apply (ext_cont hT (curve hT F p))
  have hi := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Icc 0 T)
  exact (hp.add hi).congr (fun _ hs => curve_time hT F p hs) (curve_time hT F p ht)

lemma curve_const_deriv (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (x : E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (extCurve hT (curve hT F (ContinuousMap.const _ x)))
      (extCurve hT F t (extCurve hT (curve hT F (ContinuousMap.const _ x)) t)) (Icc 0 T) t := by
  have hz : HasDerivWithinAt (extCurve hT (ContinuousMap.const _ x)) 0 (Icc 0 T) t := hasDerivWithinAt_const t _ x
  simpa only [zero_add] using curve_deriv hT F _ ht hz

lemma vol_start (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (u : Curves T E) : extCurve hT (vol hT F u) 0 = 0 := by
  rw [ext_at hT _ (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩), vol_apply]
  exact intervalIntegral.integral_same

lemma vol_deriv (hT : 0 ≤ T) (F : Curves T (E →L[ℝ] E)) (u : Curves T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (extCurve hT (vol hT F u)) (extCurve hT F t (extCurve hT u t)) (Icc 0 T) t := by
  have hc := (ext_cont hT F).clm_apply (ext_cont hT u)
  have h (s : ℝ) (hs : s ∈ Icc 0 T) :
      extCurve hT (vol hT F u) s = (∫ a in (0 : ℝ)..s, extCurve hT F a (extCurve hT u a)) := by rw [ext_at hT _ hs, vol_apply]
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt.congr h (h t ht)

end
open OMA.S_mo_180380
section
open scoped Matrix.Norms.Elementwise
lemma entryEl {n : ℕ} {f g : ℝ → Mat n} {a b : ℝ} (hg : Continuous g) (h : EqOn f g (uIcc a b)) (i j : Fin n) :
    (∫ t in a..b, f t) i j = ∫ t in a..b, g t i j := by
  let L : Mat n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [intervalIntegral.integral_congr h]
  exact (L.intervalIntegral_comp_comm (hg.intervalIntegrable a b)).symm
end

open scoped Matrix.Norms.Operator
lemma entryOp {n : ℕ} {f : ℝ → Mat n} {a b : ℝ} (hf : Continuous f) (i j : Fin n) :
    (∫ t in a..b, f t) i j = ∫ t in a..b, f t i j := by
  let L : Mat n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact (L.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

set_option maxHeartbeats 2000000 in
lemma variation_op {n : ℕ} {T : ℝ} {O : Mat n} {U B B' V : ℝ → Mat n}
    (hT : 0 ≤ T) (hu : Continuous U) (hb : Continuous B') (hv : Continuous V)
    (hB : EqOn B' B (Icc 0 T)) (hi : ∀ t ∈ Icc 0 T, (U t)⁻¹ = V t) :
    firstVariation T O U B = objective O (U T * (∫ t in (0 : ℝ)..T, V t * B' t * U t)) := by
  unfold firstVariation
  congr 2
  ext i j
  let f : ℝ → Mat n := fun t => V t * B' t * U t
  have hf : Continuous f := (hv.mul hb).mul hu
  refine (entryEl hf ?_ i j).trans (entryOp hf i j).symm
  rw [uIcc_of_le hT]
  intro t ht
  dsimp [f]
  rw [hi t ht, hB ht]

noncomputable def objCL {n : ℕ} (O : Mat n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := objective O
    map_add' := by intro x y; simp [objective, Matrix.conjTranspose_add, add_mul]
    map_smul' := by intro r x; simp [objective, Matrix.conjTranspose_smul] }

lemma obj_self {n : ℕ} {O : Mat n} (h : objective O O = 0) : O = 0 := by
  classical
  have hh : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (O j i) = 0 := by
    simpa [objective, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_re,
      Complex.normSq_apply, sub_neg_eq_add, mul_comm] using h
  ext j i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (O j i)))).1 hh i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (O j i))).1 hi j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

lemma bump_integral (T : ℝ) : (∫ t in (0 : ℝ)..T, t * (T - t)) = T ^ 3 / 6 := by
  have h (t : ℝ) : t * (T - t) = T * t - t ^ 2 := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · have h1 : (∫ t in (0 : ℝ)..T, t) = T ^ 2 / 2 := by simpa using (integral_pow (a := 0) (b := T) 1)
    rw [h1, integral_pow]
    simp
    ring
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_id.pow 2).intervalIntegrable _ _

set_option maxHeartbeats 2000000 in
lemma stationary {n : ℕ} {T : ℝ} {O : Mat n} {U V : ℝ → Mat n}
    (hT : 0 < T) (hu : Continuous U) (hv : Continuous V)
    (hi : ∀ t ∈ Icc 0 T, V t * U t = 1)
    (hz : ∀ B : ℝ → Mat n, Admissible T B → firstVariation T O U B = 0) : O = 0 := by
  let K := V T * O
  let B : ℝ → Mat n := fun t => (t * (T - t)) • (U t * K * V t)
  have hb : Continuous B := (continuous_id.mul (continuous_const.sub continuous_id)).smul ((hu.mul continuous_const).mul hv)
  have ha : Admissible T B := ⟨hb.continuousOn, by simp [B], by simp [B]⟩
  have hx := hz B ha
  rw [variation_op (B := B) (B' := B) hT.le hu hb hv (fun _ _ => rfl) (fun t ht => Matrix.inv_eq_left_inv (hi t ht))] at hx
  have hI : (∫ t in (0 : ℝ)..T, V t * B t * U t) = (T ^ 3 / 6) • K := by
    rw [← bump_integral T, ← intervalIntegral.integral_smul_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    intro t ht
    dsimp [B]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc
      V t * (U t * K * V t) * U t = ((V t * U t) * K) * (V t * U t) := by simp only [mul_assoc]
      _ = K := by rw [hi t ht, one_mul, mul_one]
  have hK : U T * K = O := by rw [show K = V T * O by rfl, ← mul_assoc, mul_eq_one_comm.mp (hi T ⟨hT.le, le_rfl⟩), one_mul]
  rw [hI, mul_smul_comm, hK] at hx
  change objCL O ((T ^ 3 / 6) • O) = 0 at hx
  rw [map_smul, smul_eq_mul] at hx
  exact obj_self ((mul_eq_zero.mp hx).resolve_left (by positivity))

noncomputable def cut {n : ℕ} (T : ℝ) (A : ℝ → Mat n) : Curves T (Mat n) := by
  classical
  exact if h : ContinuousOn A (Icc 0 T) then ⟨fun t => A t, continuousOn_iff_continuous_domRestrict.mp h⟩ else 0

lemma cut_at {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {A : ℝ → Mat n} (hA : ContinuousOn A (Icc 0 T)) :
    EqOn (extCurve hT (cut T A)) A (Icc 0 T) := by
  intro t ht
  rw [ext_at hT _ ht, cut, dif_pos hA]
  rfl

noncomputable def act {n : ℕ} {T : ℝ} (L : Mat n →L[ℝ] Mat n →L[ℝ] Mat n) (A : Curves T (Mat n)) : Curves T (Mat n →L[ℝ] Mat n) :=
  ⟨fun t => L (A t), L.continuous.comp A.continuous⟩

noncomputable def lmul (n : ℕ) : Mat n →L[ℝ] Mat n →L[ℝ] Mat n := ContinuousLinearMap.mul ℝ _
noncomputable def rmul (n : ℕ) : Mat n →L[ℝ] Mat n →L[ℝ] Mat n := -(lmul n).flip

lemma act_perturb {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (A B : Curves T (Mat n)) (r t : ℝ) (M : Mat n) :
    extCurve hT (act (lmul n) A + r • act (lmul n) B) t M = (extCurve hT A t + r • extCurve hT B t) * M := by
  change extCurve hT A t * M + r • (extCurve hT B t * M) = _
  rw [add_mul, smul_mul_assoc]

set_option maxHeartbeats 3000000 in
lemma adjoint_const {n : ℕ} {T : ℝ} {A U V : ℝ → Mat n}
    (hu0 : U 0 = 1) (hv0 : V 0 = 1)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (A t * U t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (-(V t * A t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, V t * U t = 1 := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun s => (V s * U s : Mat n)) (0 : Mat n) (Icc 0 T) t := by
    have hh := (hv t ht).mul (hu t ht)
    have he : -(V t * A t) * U t + V t * (A t * U t) = 0 := by noncomm_ring
    rw [he] at hh
    exact hh
  intro t ht
  have hh := ftcWithin (f := fun s => V s * U s) (g := fun _ : ℝ => (0 : Mat n)) continuous_const hd ht
  exact sub_eq_zero.mp (by simpa [hu0, hv0] using hh.symm)

set_option maxHeartbeats 3000000 in
lemma forced_integral {n : ℕ} {T : ℝ} {A B U V W : ℝ → Mat n}
    (hT : 0 ≤ T) (hB : Continuous B) (hU : Continuous U) (hV : Continuous V)
    (hw0 : W 0 = 0)
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt W (B t * U t + A t * W t) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (-(V t * A t)) (Icc 0 T) t)
    (hi : V T * U T = 1) :
    W T = U T * (∫ s in (0 : ℝ)..T, V s * B s * U s) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun s => (V s * W s : Mat n)) (V t * B t * U t) (Icc 0 T) t := by
    have hh := (hv t ht).mul (hw t ht)
    have he : -(V t * A t) * W t + V t * (B t * U t + A t * W t) = V t * B t * U t := by noncomm_ring
    rw [he] at hh
    exact hh
  have hI := ftcWithin (f := fun s => V s * W s) (g := fun s => V s * B s * U s) ((hV.mul hB).mul hU) hd (t := T) ⟨hT, le_rfl⟩
  simp only [hw0, mul_zero, sub_zero] at hI
  rw [hI, ← mul_assoc, mul_eq_one_comm.mp hi, one_mul]

set_option maxHeartbeats 6000000 in
lemma solve {n : ℕ} {T : ℝ} (hT : 0 < T) (O : Mat n) (A : ℝ → Mat n) (hA : ContinuousOn A (Icc 0 T)) :
    ∃ U : (ℝ → Mat n) → ℝ → ℝ → Mat n,
        (∀ B : ℝ → Mat n, Admissible T B → ∀ ε : ℝ,
          Solves T (fun t => A t + ε • B t) (U B ε)) ∧
        (∀ B : ℝ → Mat n, Admissible T B →
          HasDerivAt (fun ε : ℝ => objective O (U B ε T))
            (firstVariation T O (U B 0) B) 0) ∧
        ((∀ B : ℝ → Mat n, Admissible T B →
          HasDerivAt (fun ε : ℝ => objective O (U B ε T)) 0 0) ↔ O = 0) := by
  let h := hT.le
  let a := cut T A
  let F := act (lmul n) a
  let R := act (rmul n) a
  let p : Curves T (Mat n) := ContinuousMap.const _ 1
  let x := curve h F p
  let u := extCurve h x
  let v := extCurve h (curve h R p)
  let U (B : ℝ → Mat n) (r : ℝ) := extCurve h (curve h (F + r • act (lmul n) (cut T B)) p)
  have hU0 (B : ℝ → Mat n) : U B 0 = u := congrArg (extCurve h) (curve_zero h F (act (lmul n) (cut T B)) p)
  have huc : Continuous u := ext_cont _ _
  have hvc : Continuous v := ext_cont _ _
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt u (extCurve h a t * u t) (Icc 0 T) t := by
    exact curve_const_deriv h F (1 : Mat n) ht
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt v (-(v t * extCurve h a t)) (Icc 0 T) t := by
    exact curve_const_deriv h R (1 : Mat n) ht
  have hinv : ∀ t ∈ Icc 0 T, v t * u t = 1 := adjoint_const
    (curve_start h F p) (curve_start h R p) hu hv
  have hsol (B : ℝ → Mat n) (hB : Admissible T B) (r : ℝ) : Solves T (fun t => A t + r • B t) (U B r) := by
    refine ⟨curve_start h _ p, ?_⟩
    intro t ht
    have he := act_perturb h a (cut T B) r t (U B r t)
    rw [cut_at h hA ht, cut_at h hB.1 ht] at he
    have hh : HasDerivWithinAt (U B r)
        (extCurve h (act (lmul n) a + r • act (lmul n) (cut T B)) t (U B r t)) (Icc 0 T) t := by
      exact curve_const_deriv h (F + r • act (lmul n) (cut T B)) (1 : Mat n) ht
    rw [he] at hh
    exact hh
  have hvar (B : ℝ → Mat n) (hB : Admissible T B) :
      HasDerivAt (fun r : ℝ => objective O (U B r T)) (firstVariation T O u B) 0 := by
    let G := act (lmul n) (cut T B)
    let w := extCurve h (curve h F (vol h G x))
    have hw0 : w 0 = 0 := (curve_start h F (vol h G x)).trans (vol_start h G x)
    have hw (t : ℝ) (ht : t ∈ Icc 0 T) :
        HasDerivWithinAt w (extCurve h (cut T B) t * u t + extCurve h a t * w t) (Icc 0 T) t := by
      exact curve_deriv h F (vol h G x) ht (vol_deriv h G x ht)
    have hwT := forced_integral h (ext_cont h (cut T B)) huc hvc hw0 hw hv (hinv T ⟨h, le_rfl⟩)
    have hh' : HasDerivAt (fun r : ℝ => objective O (U B r T)) (objective O (w T)) 0 := by
      exact curve_obs h F G p (objCL O) (projIcc 0 T h T)
    rw [hwT] at hh'
    rw [variation_op h huc (ext_cont h (cut T B)) hvc (cut_at h hB.1) (fun t ht => Matrix.inv_eq_left_inv (hinv t ht))]
    exact hh'
  refine ⟨U, hsol, fun B hB => ?_, ?_⟩
  · rw [hU0 B]
    exact hvar B hB
  · constructor
    · intro hz
      apply stationary hT huc hvc hinv
      intro B hB
      exact (hvar B hB).unique (hz B hB)
    · rintro rfl B hB
      simp only [objective, mul_zero, Matrix.trace_zero, Complex.zero_re]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
end OMA.Dyson

open scoped Matrix.Norms.Operator
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro n T O A hT hA
  exact OMA.Dyson.solve hT O A hA
