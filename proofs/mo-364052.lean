import OMAStatements.S_mo_364052
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_364052.main := by
  intro n μ _ _ k i j
  classical
  -- determinant is plus or minus one
  have hdetsq : ∀ U : OMA.S_mo_364052.Ortho n, U.val.det = 1 ∨ U.val.det = -1 := by
    intro U
    have h0 := U.2
    rw [Matrix.mem_orthogonalGroup_iff] at h0
    have h := congrArg Matrix.det h0
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact mul_self_eq_one_iff.mp h
  -- entries bounded
  have hentry : ∀ (U : OMA.S_mo_364052.Ortho n) (a b : OMA.S_mo_364052.Idx n),
      |U.val a b| ≤ 1 := by
    intro U a b
    have h0 := U.2
    rw [Matrix.mem_orthogonalGroup_iff] at h0
    have h := congrFun (congrFun h0 a) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    have h2 : U.val a b * U.val a b ≤ ∑ x, U.val a x * U.val a x :=
      Finset.single_le_sum (f := fun x => U.val a x * U.val a x)
        (fun x _ => mul_self_nonneg _) (Finset.mem_univ b)
    rw [h] at h2
    exact abs_le_one_iff_mul_self_le_one.mpr h2
  have hcontE : ∀ (a b : OMA.S_mo_364052.Idx n),
      Continuous (fun U : OMA.S_mo_364052.Ortho n => U.val a b) := by
    intro a b
    exact continuous_subtype_val.matrix_elem a b
  have hint : ∀ F : OMA.S_mo_364052.Ortho n → ℝ, Continuous F → (∀ U, |F U| ≤ 1) →
      Integrable F μ := by
    intro F hF hb
    exact Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  set m : OMA.S_mo_364052.Ortho n → ℝ := OMA.S_mo_364052.monomial i j with hm
  have hmc : Continuous m := by
    rw [hm]; unfold OMA.S_mo_364052.monomial
    exact continuous_finset_prod _ (fun l _ => hcontE _ _)
  have hmb : ∀ U, |m U| ≤ 1 := by
    intro U
    rw [hm]; unfold OMA.S_mo_364052.monomial
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hentry U _ _)
  have hPc : ∀ σ : Equiv.Perm (OMA.S_mo_364052.Idx n),
      Continuous (fun U : OMA.S_mo_364052.Ortho n => ∏ a, U.val (σ a) a) :=
    fun σ => continuous_finset_prod _ (fun l _ => hcontE _ _)
  have hPb : ∀ (σ : Equiv.Perm (OMA.S_mo_364052.Idx n)) (U : OMA.S_mo_364052.Ortho n),
      |∏ a, U.val (σ a) a| ≤ 1 := by
    intro σ U
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hentry U _ _)
  have hmP : ∀ σ : Equiv.Perm (OMA.S_mo_364052.Idx n),
      Integrable (fun U : OMA.S_mo_364052.Ortho n => m U * ∏ a, U.val (σ a) a) μ := by
    intro σ
    refine hint (fun U => m U * ∏ a, U.val (σ a) a) (hmc.mul (hPc σ)) ?_
    intro U
    show |m U * ∏ a, U.val (σ a) a| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (hmb U) (abs_nonneg _) (hPb σ U)
  have hmi : Integrable m μ := hint m hmc hmb
  -- the sum is the integral of m times det
  have hsum : (∑ σ : Equiv.Perm (OMA.S_mo_364052.Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∫ U : OMA.S_mo_364052.Ortho n, m U * (∏ a, U.val (σ a) a) ∂μ)
      = ∫ U : OMA.S_mo_364052.Ortho n, m U * U.val.det ∂μ := by
    have hfun : (fun U : OMA.S_mo_364052.Ortho n => m U * U.val.det)
        = fun U => ∑ σ : Equiv.Perm (OMA.S_mo_364052.Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (m U * ∏ a, U.val (σ a) a) := by
      funext U
      rw [Matrix.det_apply', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    rw [hfun, integral_finset_sum _ (fun σ _ => (hmP σ).const_mul _)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul]
  have hmD : Integrable (fun U : OMA.S_mo_364052.Ortho n => m U * U.val.det) μ := by
    have hDc : Continuous (fun U : OMA.S_mo_364052.Ortho n => U.val.det) :=
      continuous_subtype_val.matrix_det
    refine hint (fun U => m U * U.val.det) (hmc.mul hDc) ?_
    intro U
    show |m U * U.val.det| ≤ 1
    rw [abs_mul]
    refine mul_le_one₀ (hmb U) (abs_nonneg _) ?_
    rcases hdetsq U with h | h <;> rw [h] <;> simp
  -- measurability of the positive part
  have hpos : MeasurableSet (OMA.S_mo_364052.positive n) := by
    have hDc : Continuous (fun U : OMA.S_mo_364052.Ortho n => U.val.det) :=
      continuous_subtype_val.matrix_det
    exact (isClosed_eq hDc continuous_const).measurableSet
  -- a reflection
  set d : OMA.S_mo_364052.Idx n → ℝ := fun a => if a = 0 then -1 else 1 with hd
  have hgmem : Matrix.diagonal d ∈ Matrix.orthogonalGroup (OMA.S_mo_364052.Idx n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    simp only [hd]
    split_ifs <;> norm_num
  set g : OMA.S_mo_364052.Ortho n := ⟨Matrix.diagonal d, hgmem⟩ with hg
  have hgdet : g.val.det = -1 := by
    simp [hg, hd, Matrix.det_diagonal, Finset.prod_ite_eq']
  have hpre : (fun U : OMA.S_mo_364052.Ortho n => g * U) ⁻¹' (OMA.S_mo_364052.positive n)
      = (OMA.S_mo_364052.positive n)ᶜ := by
    ext U
    simp only [Set.mem_preimage, OMA.S_mo_364052.positive, Set.mem_setOf_eq, Set.mem_compl_iff]
    have : (g * U).val.det = - U.val.det := by
      rw [Submonoid.coe_mul, Matrix.det_mul, hgdet]; ring
    rw [this]
    rcases hdetsq U with h | h <;> rw [h] <;> norm_num
  have hmeasmul : Measurable (fun U : OMA.S_mo_364052.Ortho n => g * U) :=
    (continuous_const.mul continuous_id).measurable
  have hμeq : μ (OMA.S_mo_364052.positive n)ᶜ = μ (OMA.S_mo_364052.positive n) := by
    rw [← hpre, ← Measure.map_apply hmeasmul hpos, map_mul_left_eq_self]
  have hhalf : μ.real (OMA.S_mo_364052.positive n) = 1 / 2 := by
    have h1 := measure_add_measure_compl (μ := μ) hpos
    rw [hμeq, measure_univ] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    unfold Measure.real
    linarith
  have hadd : (∫ U, m U ∂μ) + ∫ U : OMA.S_mo_364052.Ortho n, m U * U.val.det ∂μ
      = ∫ U : OMA.S_mo_364052.Ortho n, (m U + m U * U.val.det) ∂μ := (integral_add hmi hmD).symm
  have hsplit : ∫ U : OMA.S_mo_364052.Ortho n, (m U + m U * U.val.det) ∂μ
      = (∫ U in OMA.S_mo_364052.positive n, (m U + m U * U.val.det) ∂μ)
        + ∫ U in (OMA.S_mo_364052.positive n)ᶜ, (m U + m U * U.val.det) ∂μ :=
    (integral_add_compl hpos (hmi.add hmD)).symm
  rw [hsum, hhalf, hadd, hsplit]
  have e1 : ∫ U in OMA.S_mo_364052.positive n, (m U + m U * U.val.det) ∂μ
      = ∫ U in OMA.S_mo_364052.positive n, 2 * m U ∂μ := by
    apply setIntegral_congr_fun hpos
    intro U hU
    have hU' : U.val.det = 1 := hU
    simp only [hU']; ring
  have e2 : ∫ U in (OMA.S_mo_364052.positive n)ᶜ, (m U + m U * U.val.det) ∂μ
      = ∫ U in (OMA.S_mo_364052.positive n)ᶜ, (0 : ℝ) ∂μ := by
    apply setIntegral_congr_fun hpos.compl
    intro U hU
    have hU' : U.val.det = -1 := (hdetsq U).resolve_left hU
    simp only [hU']; ring
  rw [e1, e2, integral_const_mul]
  simp
  ring
