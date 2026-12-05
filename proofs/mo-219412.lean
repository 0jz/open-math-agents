import OMAStatements.S_mo_219412

open Set MeasureTheory Filter
open scoped ContDiff NNReal

namespace OMA.S_mo_219412
noncomputable def cU (x : ℝ) := (2/3 : ℝ) * x ^ (3/2 : ℝ) - (2/5 : ℝ) * x ^ (5/2 : ℝ)
noncomputable def cG (x : ℝ) := x ^ (1/2 : ℝ) - x ^ (3/2 : ℝ)
noncomputable def cH (x : ℝ) := (1/2 : ℝ) * x ^ (-(1/2) : ℝ) - (3/2 : ℝ) * x ^ (1/2 : ℝ)
noncomputable def cA (x : ℝ) := (cH x - cU x) / cG x

lemma cU_deriv (x : ℝ) : HasDerivAt cU (cG x) x := by
  have h := ((Real.hasDerivAt_rpow_const (x := x) (p := 3/2) (Or.inr (by norm_num))).const_mul (2/3)).sub
    ((Real.hasDerivAt_rpow_const (x := x) (p := 5/2) (Or.inr (by norm_num))).const_mul (2/5))
  convert h using 1 <;> first | rfl | (simp [cG]; norm_num; ring)

lemma cG_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt cG (cH x) x := by
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := 1/2) (Or.inl hx.ne')).sub
    (Real.hasDerivAt_rpow_const (x := x) (p := 3/2) (Or.inl hx.ne'))
  convert h using 1 <;> first | rfl | norm_num [cH]

lemma cU_cont : Continuous cU := continuous_iff_continuousAt.mpr fun x => (cU_deriv x).continuousAt
lemma cG_cont : Continuous cG := by
  unfold cG
  exact (Real.continuous_rpow_const (by norm_num)).sub (Real.continuous_rpow_const (by norm_num))

lemma cG_factor {x : ℝ} (hx : 0 ≤ x) : cG x = x ^ (1/2 : ℝ) * (1-x) := by
  have he : (3/2 : ℝ) = 1/2 + 1 := by norm_num
  unfold cG
  rw [he, Real.rpow_add' hx (by norm_num), Real.rpow_one]
  ring

lemma cG_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < cG x := by
  rw [cG_factor hx.1.le]
  exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (sub_pos.mpr hx.2)

lemma cG_zero : cG 0 = 0 := by simp [cG_factor (le_refl (0 : ℝ))]
lemma cG_one : cG 1 = 0 := by simp [cG]

lemma cA_smooth : ContDiffOn ℝ ∞ cA (Ioo 0 1) := by
  intro x hx
  have hh : ∀ p : ℝ, ContDiffAt ℝ ∞ (fun t : ℝ => t ^ p) x := fun p =>
    Real.contDiffAt_rpow_const_of_ne (mem_Ioo.mp hx).1.ne'
  have hg := (cG_pos hx).ne'
  unfold cA cH cU cG at *
  exact (((contDiffAt_const.mul (hh _)).sub (contDiffAt_const.mul (hh _))).sub
    ((contDiffAt_const.mul (hh _)).sub (contDiffAt_const.mul (hh _)))).div
      ((hh _).sub (hh _)) hg |>.contDiffWithinAt

abbrev cI := Ioo (0 : ℝ) 1
abbrev cJ := Icc (0 : ℝ) 1
lemma c_closureI : closure cI = cJ := closure_Ioo (by norm_num)
lemma c_open : IsOpen square := isOpen_Ioo.prod isOpen_Ioo
lemma c_closure : closure square = cJ ×ˢ cJ := by rw [square, closure_prod_eq, c_closureI]
lemma c_compact : IsCompact (closure square) := by rw [c_closure]; exact isCompact_Icc.prod isCompact_Icc

lemma c_not_smooth (v : Plane → ℝ) (hv : v =ᵐ[squareMeasure] (fun z => cU z.1)) :
    ¬ ContDiffOn ℝ 2 v (closure square) := by
  intro hs
  have he := Measure.eqOn_open_of_ae_eq hv c_open (hs.continuousOn.mono subset_closure)
    (cU_cont.comp continuous_fst).continuousOn
  have he' := he.of_subset_closure hs.continuousOn (cU_cont.comp continuous_fst).continuousOn subset_closure (Subset.rfl)
  have hm : MapsTo (fun x : ℝ => (x, (1/2 : ℝ))) cJ (closure square) := by
    rw [c_closure]
    intro x hx
    exact ⟨hx, by norm_num⟩
  have hu : ContDiffOn ℝ 2 cU cJ := by
    have hh : ContDiff ℝ 2 (fun x : ℝ => (x, (1/2 : ℝ))) := by fun_prop
    exact (hs.comp hh.contDiffOn hm).congr fun x hx => (he' (hm hx)).symm
  have hj : UniqueDiffOn ℝ cJ := uniqueDiffOn_Icc (by norm_num)
  have hd : ContDiffOn ℝ 1 (derivWithin cU cJ) cJ := hu.derivWithin hj (by norm_num)
  have hg : ContDiffOn ℝ 1 cG cJ := hd.congr fun x hx => ((cU_deriv x).hasDerivWithinAt.derivWithin (hj x hx)).symm
  have h0 : (0 : ℝ) ∈ cJ := by norm_num
  have h := (hg.differentiableOn (by norm_num) 0 h0).hasDerivWithinAt
  have hh := h.mul h
  rw [cG_zero, zero_mul, mul_zero, add_zero] at hh
  have heq : EqOn (fun x => cG x * cG x) (fun x => x * ((1-x)*(1-x))) cJ := by
    intro x hx
    simp only [cG_factor hx.1]
    have hsq : x ^ (1/2 : ℝ) * x ^ (1/2 : ℝ) = x := by
      rw [← Real.rpow_add' hx.1 (by norm_num), show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
    linear_combination (1-x)^2 * hsq
  have hp : HasDerivAt (fun x : ℝ => x * ((1-x)*(1-x))) 1 0 := by
    have hi := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    convert (hasDerivAt_id (0 : ℝ)).mul (hi.mul hi) using 1 <;> first | rfl | norm_num
  have hh' := hh.congr heq.symm (heq h0).symm
  exact zero_ne_one ((hh'.derivWithin (hj 0 h0)).symm.trans (hp.hasDerivWithinAt.derivWithin (hj 0 h0)))

noncomputable abbrev cM : Measure ℝ := volume.restrict cI
lemma c_prod : squareMeasure = cM.prod cM := by
  rw [squareMeasure, square, Measure.volume_eq_prod, Measure.prod_restrict]
lemma cIoc : cM = volume.restrict (Ioc (0 : ℝ) 1) := Measure.restrict_congr_set Ioo_ae_eq_Ioc
lemma c_intH : Integrable (fun z : Plane => cH z.1) squareMeasure := by
  rw [c_prod, cIoc]
  apply Integrable.comp_fst
  exact (((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1/2 : ℝ))).const_mul (1/2)).sub
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (1/2 : ℝ))).const_mul (3/2))).1

lemma c_mem {f : Plane → ℝ} (hf : Continuous f) : MemLp f 2 squareMeasure := by
  let : IsFiniteMeasure squareMeasure := by rw [c_prod]; infer_instance
  obtain ⟨B, hB⟩ := (c_compact.image hf.norm).bddAbove
  apply MemLp.of_bound hf.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem c_open.measurableSet] with z hz
  exact hB ⟨z, subset_closure hz, rfl⟩

lemma c_int {f : Plane → ℝ} (hf : Continuous f) : Integrable f squareMeasure :=
  (ContinuousOn.integrableOn_compact c_compact hf.continuousOn).mono_set subset_closure

lemma c_intH_mul {f : Plane → ℝ} (hf : Continuous f) : Integrable (fun z => cH z.1 * f z) squareMeasure :=
  (show IntegrableOn (fun z : Plane => cH z.1) square volume from c_intH).mul_continuousOn_of_subset
    hf.continuousOn c_open.measurableSet c_compact subset_closure

lemma c_FTC {F D : ℝ → ℝ} (hc : Continuous F) (hd : ∀ x ∈ cI, HasDerivAt F (D x) x)
    (hi : Integrable D cM) : (∫ x, D x ∂cM) = F 1 - F 0 := by
  rw [cIoc] at hi ⊢
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc.continuousOn hd
    ⟨hi, by simp⟩

lemma c_dx {φ : Plane → ℝ} (h : Differentiable ℝ φ) (x y : ℝ) :
    HasDerivAt (fun t => φ (t,y)) ((fderiv ℝ φ (x,y)) (1,0)) x :=
  (h (x,y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

lemma c_dy {φ : Plane → ℝ} (h : Differentiable ℝ φ) (x y : ℝ) :
    HasDerivAt (fun t => φ (x,t)) ((fderiv ℝ φ (x,y)) (0,1)) y :=
  (h (x,y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

lemma c_int_x {D : Plane → ℝ} (hi : Integrable D squareMeasure) (F : ℝ → ℝ → ℝ)
    (hc : ∀ y, Continuous (fun x => F x y)) (hd : ∀ y x, x ∈ cI → HasDerivAt (fun t => F t y) (D (x,y)) x)
    (hb : ∀ y, F 1 y = F 0 y) : (∫ z, D z ∂squareMeasure) = 0 := by
  rw [c_prod] at hi ⊢
  rw [integral_prod_symm D hi]
  calc
    _ = ∫ y : ℝ, (0 : ℝ) ∂cM := by
      apply integral_congr_ae
      filter_upwards [hi.prod_left_ae] with y hy
      rw [c_FTC (hc y) (hd y) hy, hb y, sub_self]
    _ = 0 := integral_zero _ _

lemma c_int_y {D : Plane → ℝ} (hi : Integrable D squareMeasure) (F : ℝ → ℝ → ℝ)
    (hc : ∀ x, Continuous (F x)) (hd : ∀ x y, y ∈ cI → HasDerivAt (F x) (D (x,y)) y)
    (hb : ∀ x, F x 1 = F x 0) : (∫ z, D z ∂squareMeasure) = 0 := by
  rw [c_prod] at hi ⊢
  rw [integral_prod D hi]
  calc
    _ = ∫ x : ℝ, (0 : ℝ) ∂cM := by
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae] with x hx
      rw [c_FTC (hc x) (hd x) hx, hb x, sub_self]
    _ = 0 := integral_zero _ _

lemma c_bd {φ : Plane → ℝ} (h : tsupport φ ⊆ square) {z : Plane} (hz : z ∉ square) : φ z = 0 := by
  by_contra hn
  exact hz (h (subset_tsupport φ hn))

lemma c_coeff {x : ℝ} (hx : x ∈ cI) : cA x * cG x = cH x - cU x := by
  exact div_mul_cancel₀ _ (cG_pos hx).ne'

lemma c_weak : IsWeakNeumannSolution cA 0 0 (fun z => cU z.1) := by
  have hu := cU_cont.comp (continuous_fst : Continuous (Prod.fst : Plane → ℝ))
  have hg := cG_cont.comp (continuous_fst : Continuous (Prod.fst : Plane → ℝ))
  refine ⟨c_mem hu, fun z => cG z.1, 0, c_mem hg, c_mem continuous_const, ?_, ?_, ?_, ?_⟩
  · intro φ hφ _ hs
    have hD := hφ.differentiable (by norm_num)
    have hF := hφ.continuous_fderiv (by norm_num)
    have h1 : Integrable (fun z => cG z.1 * φ z) squareMeasure := c_int (hg.mul hφ.continuous)
    have h2 : Integrable (fun z => cU z.1 * (fderiv ℝ φ z) (1,0)) squareMeasure :=
      c_int (hu.mul (hF.clm_apply (continuous_const (y := ((1,0) : Plane)))))
    have he : (∫ z, (cG z.1 * φ z + cU z.1 * (fderiv ℝ φ z) (1,0)) ∂squareMeasure) = 0 := by
      apply c_int_x (h1.add h2) (fun x y => cU x * φ (x,y))
      · intro y
        exact cU_cont.mul (hφ.continuous.comp (by fun_prop))
      · intro y x _
        exact (cU_deriv x).mul (c_dx hD x y)
      · intro y
        rw [c_bd hs (z := (1,y)) (by simp [square]), c_bd hs (z := (0,y)) (by simp [square]), mul_zero, mul_zero]
    rw [integral_add h1 h2] at he
    exact eq_neg_of_add_eq_zero_left he
  · intro φ hφ _ hs
    have hD := hφ.differentiable (by norm_num)
    have hF := hφ.continuous_fderiv (by norm_num)
    have h2 := c_int (hu.mul (hF.clm_apply (continuous_const (y := ((0,1) : Plane)))))
    have he : (∫ z, cU z.1 * (fderiv ℝ φ z) (0,1) ∂squareMeasure) = 0 := by
      apply c_int_y h2 (fun x y => cU x * φ (x,y))
      · intro x
        exact continuous_const.mul (hφ.continuous.comp (by fun_prop))
      · intro x y _
        exact (c_dy hD x y).const_mul (cU x)
      · intro x
        rw [c_bd hs (z := (x,1)) (by simp [square]), c_bd hs (z := (x,0)) (by simp [square]), mul_zero]
    simp [he]
  · apply (c_intH.sub (c_int hu)).congr
    filter_upwards [ae_restrict_mem c_open.measurableSet] with z hz
    simp [c_coeff hz.1]
  · intro φ hφ
    have hD := hφ.differentiable (by norm_num)
    have hF := hφ.continuous_fderiv (by norm_num)
    have h1 := c_int (hg.mul (hF.clm_apply (continuous_const (y := ((1,0) : Plane)))))
    have h2 := c_intH_mul hφ.continuous
    have he : (∫ z, (cH z.1 * φ z + cG z.1 * (fderiv ℝ φ z) (1,0)) ∂squareMeasure) = 0 := by
      apply c_int_x (h2.add h1) (fun x y => cG x * φ (x,y))
      · intro y
        exact cG_cont.mul (hφ.continuous.comp (by fun_prop))
      · intro y x hx
        exact (cG_deriv hx.1).mul (c_dx hD x y)
      · intro y
        simp [cG_zero, cG_one]
    calc
      _ = ∫ z, (cH z.1 * φ z + cG z.1 * (fderiv ℝ φ z) (1,0)) ∂squareMeasure := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem c_open.measurableSet] with z hz
        simp [c_coeff hz.1]
        ring
      _ = 0 := he
      _ = _ := by simp
end OMA.S_mo_219412

open OMA.S_mo_219412 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219412.main) := by
  intro h
  rcases h (1/2) cA 0 0 (fun z => cU z.1)
    (by norm_num) (by norm_num) cA_smooth (by change ContDiffOn ℝ ∞ (fun _ : ℝ => (0 : ℝ)) _; fun_prop)
    ⟨0, by simp [HolderOnWith]⟩ c_weak with ⟨v, hv, hs, _⟩
  exact c_not_smooth v hv hs