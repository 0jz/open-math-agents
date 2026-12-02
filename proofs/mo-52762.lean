import OMAStatements.S_mo_52762
import Mathlib

namespace OMA.P52762

open Filter Topology

noncomputable def ff (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![-(y 2 * y 1), y 2 * y 0, -(y 2) ^ 3]

noncomputable def VV (y : Fin 3 → ℝ) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

noncomputable def LL (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (2 * y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 + (2 * y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
    + (2 * y 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

lemma hasFDeriv_VV (y : Fin 3 → ℝ) : HasFDerivAt VV (LL y) y := by
  have h : ∀ i : Fin 3, HasFDerivAt (fun z : Fin 3 → ℝ => z i ^ 2)
      ((2 * y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) y := by
    intro i
    have := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i y).pow 2
    refine this.congr_fderiv ?_
    norm_num
  exact ((h 0).add (h 1)).add (h 2)

lemma fderiv_VV (y v : Fin 3 → ℝ) :
    fderiv ℝ VV y v = 2 * y 0 * v 0 + 2 * y 1 * v 1 + 2 * y 2 * v 2 := by
  rw [(hasFDeriv_VV y).fderiv]; simp [LL]

lemma contDiff_ff : ContDiff ℝ 1 ff := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simp only [ff]
    exact ((contDiff_apply ℝ ℝ 2).mul (contDiff_apply ℝ ℝ 1)).neg
  · simp only [ff]
    exact (contDiff_apply ℝ ℝ 2).mul (contDiff_apply ℝ ℝ 0)
  · simp only [ff]
    exact ((contDiff_apply ℝ ℝ 2).pow 3).neg

lemma contDiff_VV : ContDiff ℝ 1 VV := by
  unfold VV
  exact (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)).add
    ((contDiff_apply ℝ ℝ 2).pow 2)

noncomputable def xx (t : ℝ) : Fin 3 → ℝ :=
  ![Real.cos (Real.sqrt (2 * t + 1)), Real.sin (Real.sqrt (2 * t + 1)),
    1 / Real.sqrt (2 * t + 1)]

lemma hasDeriv_xx (t : ℝ) (ht : 0 ≤ t) : HasDerivAt xx (ff (xx t)) t := by
  have hpos : 0 < 2 * t + 1 := by linarith
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (2 * t + 1))
      (2 / (2 * Real.sqrt (2 * t + 1))) t := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
    have := h1.sqrt hpos.ne'
    simpa using this
  have sp : 0 < Real.sqrt (2 * t + 1) := Real.sqrt_pos.mpr hpos
  set s := Real.sqrt (2 * t + 1) with hsdef
  have hs' : 2 / (2 * s) = 1 / s := by field_simp
  rw [hs'] at hs
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have e : (fun x => xx x 0) = fun x => Real.cos (Real.sqrt (2 * x + 1)) := by
      funext x; simp [xx]
    show HasDerivAt (fun x => xx x 0) _ t
    rw [e]
    refine hs.cos.congr_deriv ?_
    simp [ff, xx, hsdef]; ring
  · have e : (fun x => xx x 1) = fun x => Real.sin (Real.sqrt (2 * x + 1)) := by
      funext x; simp [xx]
    show HasDerivAt (fun x => xx x 1) _ t
    rw [e]
    refine hs.sin.congr_deriv ?_
    simp [ff, xx, hsdef]; ring
  · have e : (fun x => xx x 2) = fun x => (Real.sqrt (2 * x + 1))⁻¹ := by
      funext x; simp [xx]
    show HasDerivAt (fun x => xx x 2) _ t
    rw [e]
    refine (hs.inv sp.ne').congr_deriv ?_
    simp [ff, xx, hsdef]; field_simp

lemma not_tendsto_cos (L : ℝ) : ¬ Tendsto Real.cos atTop (𝓝 L) := by
  intro h
  have hn : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hn2 : Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ) + Real.pi) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hn
  have a1 := h.comp hn
  have a2 := h.comp hn2
  have e1 : (Real.cos ∘ fun n : ℕ => 2 * Real.pi * (n : ℝ)) = fun _ => 1 := by
    funext n; simp only [Function.comp]
    rw [show 2 * Real.pi * (n : ℝ) = (n : ℕ) * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi n
  have e2 : (Real.cos ∘ fun n : ℕ => 2 * Real.pi * (n : ℝ) + Real.pi) = fun _ => -1 := by
    funext n; simp only [Function.comp]
    rw [Real.cos_add_pi, show 2 * Real.pi * (n : ℝ) = (n : ℕ) * (2 * Real.pi) by ring,
      Real.cos_nat_mul_two_pi]
  rw [e1] at a1; rw [e2] at a2
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) a1
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (-1 : ℝ))) a2
  linarith

lemma norm_sq_le (y : Fin 3 → ℝ) : ‖y‖ ^ 2 ≤ VV y := by
  have hV : 0 ≤ VV y := by unfold VV; positivity
  have : ‖y‖ ≤ Real.sqrt (VV y) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    fin_cases i <;> simp [VV] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  calc ‖y‖ ^ 2 ≤ Real.sqrt (VV y) ^ 2 := by gcongr
    _ = VV y := Real.sq_sqrt hV

end OMA.P52762

open Filter Topology OMA.P52762 in
theorem OMA.solution : type_of% @OMA.S_mo_52762.main := by
  refine ⟨3, ff, VV, xx, contDiff_ff, ⟨0, ![1, 0, 0], ?_, ?_, ?_⟩, contDiff_VV, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · funext i; fin_cases i <;> simp [ff]
  · funext i; fin_cases i <;> simp [ff]
  · intro y
    rw [fderiv_VV]
    simp only [ff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [pow_two_nonneg (y 2 ^ 2)]
  · intro y hy
    rw [fderiv_VV] at hy
    simp only [ff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hy
    have h2 : y 2 = 0 := by
      have : y 2 ^ 4 = 0 := by nlinarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    funext i; fin_cases i <;> simp [ff, h2]
  · have h1 : Tendsto (fun y : Fin 3 → ℝ => ‖y‖ ^ 2) (cocompact _) atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_norm_cocompact_atTop
    exact tendsto_atTop_mono norm_sq_le h1
  · intro t ht
    exact (hasDeriv_xx t ht).hasDerivWithinAt
  · rintro ⟨p, -, hp⟩
    have h0 : Tendsto (fun t => xx t 0) atTop (𝓝 (p 0)) :=
      ((continuous_apply 0).tendsto p).comp hp
    have hu : Tendsto (fun u : ℝ => (u ^ 2 - 1) / 2) atTop atTop := by
      have : Tendsto (fun u : ℝ => u ^ 2 - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by norm_num))
      exact this.atTop_div_const (by norm_num)
    have h3 := h0.comp hu
    apply not_tendsto_cos (p 0)
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu0
    simp only [Function.comp, xx, Matrix.cons_val_zero]
    congr 1
    rw [show 2 * ((u ^ 2 - 1) / 2) + 1 = u ^ 2 by ring, Real.sqrt_sq hu0]
