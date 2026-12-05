import OMAStatements.S_mo_410423
import Mathlib

namespace OMA.H410423

open scoped Matrix.Norms.Frobenius

lemma finrank_herm (n : ℕ) :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) = n ^ 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (imaginaryPart (A := Matrix (Fin n) (Fin n) ℂ))
  rw [ker_imaginaryPart, LinearMap.range_eq_top.mpr imaginaryPart_surjective, finrank_top] at h1
  have h2 : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℂ) = 2 * n ^ 2 := by
    rw [Module.finrank_matrix]
    simp [Complex.finrank_real_complex]
    ring
  have h3 : Module.finrank ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) =
      Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) := rfl
  omega

/-- real coordinates of a complex matrix -/
noncomputable def coords (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Bool × (Fin n × Fin n)) where
  toFun M := WithLp.toLp 2 (fun p => if p.1 then (M p.2.1 p.2.2).re else (M p.2.1 p.2.2).im)
  map_add' M N := by
    ext p; rcases p with ⟨b, i, j⟩; cases b <;> simp
  map_smul' c M := by
    ext p; rcases p with ⟨b, i, j⟩; cases b <;> simp

lemma norm_coords_sq (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : ‖coords n M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity), Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coords, LinearMap.coe_mk, AddHom.coe_mk, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

end OMA.H410423

theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  refine ⟨OMA.H410423.finrank_herm n, ?_⟩
  let S : OMA.S_mo_410423.HermitianSpace n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtype
  let f : OMA.S_mo_410423.HermitianSpace n →ₗ[ℝ] OMA.S_mo_410423.Coordinates n :=
    Real.sqrt α • (OMA.H410423.coords n ∘ₗ S)
  let g : OMA.S_mo_410423.HermitianSpace n →ₗ[ℝ] OMA.S_mo_410423.Coordinates n :=
    Real.sqrt β • (OMA.H410423.coords n ∘ₗ
      (LinearMap.mulRight ℝ (B : Matrix (Fin n) (Fin n) ℂ) -
        LinearMap.mulLeft ℝ (B : Matrix (Fin n) (Fin n) ℂ)) ∘ₗ S)
  refine ⟨(WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ (f.prod g),
    WithLp.toLp 2 (Real.sqrt α • OMA.H410423.coords n (A : Matrix (Fin n) (Fin n) ℂ), 0), ?_⟩
  intro X
  rw [WithLp.prod_norm_sq_eq_of_L2, ← OMA.H410423.norm_coords_sq, ← OMA.H410423.norm_coords_sq]
  have e1 : (((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ (f.prod g)) X -
      WithLp.toLp 2 (Real.sqrt α • OMA.H410423.coords n (A : Matrix (Fin n) (Fin n) ℂ), 0)).fst =
      Real.sqrt α • OMA.H410423.coords n ((X : Matrix (Fin n) (Fin n) ℂ) - (A : Matrix (Fin n) (Fin n) ℂ)) := by
    simp [f, S, smul_sub]
  have e2 : (((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ (f.prod g)) X -
      WithLp.toLp 2 (Real.sqrt α • OMA.H410423.coords n (A : Matrix (Fin n) (Fin n) ℂ), 0)).snd =
      Real.sqrt β • OMA.H410423.coords n ((X : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ) -
        (B : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)) := by
    simp [g, S]
  rw [e1, e2, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le]
