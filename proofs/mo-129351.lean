import OMAStatements.S_mo_129351
import Mathlib
open scoped BigOperators InnerProductSpace
open ContinuousLinearMap

private lemma bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ} {w : Fin m → H} (hw : Orthonormal ℂ w) (z : H) : ‖∑ i, ⟪w i, z⟫_ℂ • w i‖ ≤ ‖z‖ := by
  let c := fun i => ⟪w i, z⟫_ℂ
  have h := congrArg Complex.re (hw.inner_sum c c Finset.univ)
  simp only [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum, Complex.conj_mul', Complex.normSq_eq_norm_sq] at h
  have hh := hw.sum_inner_products_le (s := Finset.univ) z
  dsimp [c] at h
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  nlinarith [norm_nonneg z]

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  let w : Fin (n+1) → H := fun i => v i
  have hw : Orthonormal ℂ w := hv.comp _ Fin.val_injective
  let e := v 0
  have he : ‖e‖ = 1 := hv.norm_eq_one 0
  let a := fun i => (innerSL ℂ e).smulRight (w i)
  let b := fun i => (innerSL ℂ (w i)).smulRight e
  refine ⟨a,b,?_,?_⟩
  · intro X Y hX hY
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, a,b, ContinuousLinearMap.smulRight_apply, map_smul, innerSL_apply_apply, inner_smul_right, one_mul]
    trace_state
    simp_rw [smul_comm _ (⟪e, X e⟫_ℂ)]
    rw [← Finset.smul_sum, norm_smul]
    have hx := X.le_opNorm e
    have hc := norm_inner_le_norm (𝕜 := ℂ) e (X e)
    rw [he, mul_one] at hx
    rw [he, one_mul] at hc
    calc
      _ ≤ 1 * ‖Y z‖ := mul_le_mul (hc.trans (hx.trans hX)) (bound hw _) (norm_nonneg _) zero_le_one
      _ ≤ ‖z‖ := by simpa using (Y.le_opNorm z).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg z))
  · have h := (∑ i, b i * a i).le_opNorm e
    simpa [a,b, ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply, he, hw.norm_eq_one, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.norm_nsmul ℂ] using h
