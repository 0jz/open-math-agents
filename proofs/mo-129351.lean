import OMAStatements.S_mo_129351
import Mathlib

open scoped InnerProductSpace

private lemma norm_sq_sum_orthonormal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} {e : Fin m → H} (he : Orthonormal ℂ e) (c : Fin m → ℂ) :
    ‖∑ i : Fin m, c i • e i‖ ^ 2 = ∑ i : Fin m, ‖c i‖ ^ 2 := by
  have hite : ∀ i j : Fin m, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := orthonormal_iff_ite.mp he
  have h1 : ‖∑ i : Fin m, c i • e i‖ ^ 2 =
      (⟪∑ i : Fin m, c i • e i, ∑ j : Fin m, c j • e j⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, hite]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

private lemma bessel_fin {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} {e : Fin m → H} (he : Orthonormal ℂ e) (z : H) :
    ∑ i : Fin m, ‖⟪e i, z⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  let p : H := ∑ i : Fin m, ⟪e i, z⟫_ℂ • e i
  have hp_norm : ‖p‖ ^ 2 = ∑ i : Fin m, ‖⟪e i, z⟫_ℂ‖ ^ 2 := norm_sq_sum_orthonormal he _
  have hinner : ⟪p, z⟫_ℂ = ∑ i : Fin m, ((‖⟪e i, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : (⟪p, z⟫_ℂ).re = ∑ i : Fin m, ‖⟪e i, z⟫_ℂ‖ ^ 2 := by
    rw [hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_cast
  have h0 : 0 ≤ ‖z - p‖ ^ 2 := sq_nonneg _
  have hexp : ‖z - p‖ ^ 2 = ‖z‖ ^ 2 - 2 * (⟪p, z⟫_ℂ).re + ‖p‖ ^ 2 := by
    have hsub : ‖z - p‖ ^ 2 = (⟪z - p, z - p⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hz : ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hp : ‖p‖ ^ 2 = (⟪p, p⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hsymm : (⟪z, p⟫_ℂ).re = (⟪p, z⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [hsub, hz, hp, inner_sub_left, inner_sub_right, inner_sub_right,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, hsymm]
    ring
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  let a : Fin (n + 1) → (H →L[ℂ] H) := fun i => (innerSL ℂ (v 0)).smulRight (v i.1)
  let b : Fin (n + 1) → (H →L[ℂ] H) := fun i => (innerSL ℂ (v i.1)).smulRight (v 0)
  have hv_fin : Orthonormal ℂ (fun i : Fin (n + 1) => v i.1) :=
    hv.comp Fin.val Fin.val_injective
  have hv_self : ∀ k : ℕ, ⟪v k, v k⟫_ℂ = 1 := fun k => by
    rw [orthonormal_iff_ite.mp hv]; simp
  refine ⟨a, b, ?_, ?_⟩
  · intro X Y hX hY
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have heval : (∑ i : Fin (n + 1), a i * X * b i * Y) x =
        ⟪v 0, X (v 0)⟫_ℂ • ∑ i : Fin (n + 1), ⟪v i.1, Y x⟫_ℂ • v i.1 := by
      rw [sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change a i (X (b i (Y x))) = _
      simp only [a, b, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        map_smul, smul_smul]
      rw [mul_comm]
    rw [heval, norm_smul]
    have hc : ‖⟪v 0, X (v 0)⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪v 0, X (v 0)⟫_ℂ‖
          ≤ ‖v 0‖ * ‖X (v 0)‖ := norm_inner_le_norm _ _
        _ = ‖X (v 0)‖ := by rw [hv.1 0, one_mul]
        _ ≤ ‖X‖ * ‖v 0‖ := ContinuousLinearMap.le_opNorm X (v 0)
        _ ≤ 1 := by rw [hv.1 0, mul_one]; exact hX
    have hproj : ‖∑ i : Fin (n + 1), ⟪v i.1, Y x⟫_ℂ • v i.1‖ ≤ ‖Y x‖ := by
      have hsq : ‖∑ i : Fin (n + 1), ⟪v i.1, Y x⟫_ℂ • v i.1‖ ^ 2 ≤ ‖Y x‖ ^ 2 := by
        rw [norm_sq_sum_orthonormal hv_fin]
        exact bessel_fin hv_fin (Y x)
      nlinarith [norm_nonneg (∑ i : Fin (n + 1), ⟪v i.1, Y x⟫_ℂ • v i.1), norm_nonneg (Y x)]
    have hYx : ‖Y x‖ ≤ ‖x‖ := by
      calc ‖Y x‖ ≤ ‖Y‖ * ‖x‖ := ContinuousLinearMap.le_opNorm Y x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hY (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    calc ‖⟪v 0, X (v 0)⟫_ℂ‖ * ‖∑ i : Fin (n + 1), ⟪v i.1, Y x⟫_ℂ • v i.1‖
        ≤ 1 * ‖Y x‖ := mul_le_mul hc hproj (norm_nonneg _) zero_le_one
      _ = ‖Y x‖ := one_mul _
      _ ≤ ‖x‖ := hYx
  · have heval : (∑ i : Fin (n + 1), b i * a i) (v 0) = ((n + 1 : ℕ) : ℂ) • v 0 := by
      rw [sum_apply]
      have hterm : ∀ i : Fin (n + 1), (b i * a i) (v 0) = v 0 := by
        intro i
        change b i (a i (v 0)) = v 0
        simp only [a, b, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          hv_self, one_smul]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact (Nat.cast_smul_eq_nsmul ℂ (n + 1) (v 0)).symm
    have hle := ContinuousLinearMap.le_opNorm (∑ i : Fin (n + 1), b i * a i) (v 0)
    rw [heval, norm_smul, hv.1 0, mul_one, mul_one, Complex.norm_natCast] at hle
    exact_mod_cast hle
