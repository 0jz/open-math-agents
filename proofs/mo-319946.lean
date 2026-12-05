import OMAStatements.S_mo_319946

open OMA.S_mo_319946

namespace OMA.MO319946

abbrev E := EuclideanSpace ℝ (Fin 1)

noncomputable def quad (a x : E) : ℝ := ‖x‖ ^ 2 - Inner.inner ℝ a x

lemma quad_mix (a : E) : IsUniformlyConvex 2 1 (quad a) := by
  intro x z t ht
  have h : quad a (t • x + (1 - t) • z) = t * quad a x + (1 - t) * quad a z -
      t * (1 - t) * ‖x - z‖ ^ (2 : ℕ) := by
    simp only [quad, norm_add_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [h, Real.rpow_two]
  have hp : 0 ≤ t * (1 - t) / 2 * ‖x - z‖ ^ (2 : ℕ) :=
    mul_nonneg (div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by norm_num)) (sq_nonneg _)
  linarith

lemma quad_square (a x y : E) :
    Inner.inner ℝ x y - quad a x =
      (1 / 4 : ℝ) * ‖y + a‖ ^ 2 - ‖x - (1 / 2 : ℝ) • (y + a)‖ ^ 2 := by
  simp only [quad, norm_sub_sq_real x, real_inner_smul_right, inner_add_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm x a]
  ring

lemma quad_conjugate (a : E) :
    fenchelConjugate (quad a) = fun y => (1 / 4 : ℝ) * ‖y + a‖ ^ 2 := by
  funext y
  unfold fenchelConjugate
  let m : ℝ := (1 / 4 : ℝ) * ‖y + a‖ ^ 2
  have hmem : m ∈ Set.range (fun x : E => Inner.inner ℝ x y - quad a x) := by
    refine ⟨(1 / 2 : ℝ) • (y + a), ?_⟩
    dsimp only
    rw [quad_square]
    simp [m]
  have hub : ∀ r ∈ Set.range (fun x : E => Inner.inner ℝ x y - quad a x), r ≤ m := by
    rintro r ⟨x, rfl⟩
    dsimp only
    rw [quad_square]
    exact sub_le_self _ (sq_nonneg _)
  exact le_antisymm (csSup_le ⟨m, hmem⟩ hub) (le_csSup ⟨m, hub⟩ hmem)

lemma quad_gradient (a y : E) :
    gradient (fenchelConjugate (quad a)) y = (1 / 2 : ℝ) • (y + a) := by
  rw [quad_conjugate]
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hg := (((hasFDerivAt_id y).add_const a).norm_sq).const_mul (1 / 4 : ℝ)
  have hf : (1 / 4 : ℝ) • (2 : ℕ) • ((innerSL ℝ) (y + a)).comp (ContinuousLinearMap.id ℝ E) =
      (InnerProductSpace.toDual ℝ E) ((1 / 2 : ℝ) • (y + a)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [two_smul] <;> ring
  rw [← hf]
  exact hg

end OMA.MO319946

open OMA.MO319946

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  let a : E := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have ha : ‖a‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  obtain ⟨c, _, hc⟩ := h 1 2 1 (by norm_num) (by norm_num)
  have hzero := hc (quad 0) (quad a) 1 (quad_mix 0) (quad_mix a) (by norm_num)
    (by
      intro x
      have hx : quad 0 x - quad a x = Inner.inner ℝ a x := by
        simp only [quad, inner_zero_left, sub_zero]
        ring
      rw [hx, one_mul]
      simpa only [ha, one_mul] using abs_real_inner_le_norm a x) 0
  rw [quad_gradient, quad_gradient] at hzero
  norm_num [norm_smul, ha] at hzero
