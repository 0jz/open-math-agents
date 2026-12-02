import OMAStatements.S_mo_244453
import Mathlib

namespace OMA.W254f
open OMA.S_mo_244453
open scoped Matrix.Norms.Operator ContDiff

abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def τ : M2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℝ)

theorem τ_apply (A : M2) : τ A = A.trace := rfl

noncomputable def ent (i j : Fin 2) : M2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

theorem ent_apply (i j : Fin 2) (A : M2) : ent i j A = A i j := rfl

theorem tr_single (i j : Fin 2) (u : ℝ) (X : M2) :
    ((u • Matrix.single i j (1 : ℝ)) * X + X * (u • Matrix.single i j (1 : ℝ))).trace =
      2 * u * X j i := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] <;> ring

theorem lim_zero (φ : ℝ → ℝ) (hφ : ContinuousAt φ 0) (h : ∀ u : ℝ, u ≠ 0 → φ u = 0) : φ 0 = 0 := by
  have h1 : Filter.Tendsto φ (nhdsWithin 0 {0}ᶜ) (nhds (φ 0)) :=
    hφ.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto φ (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (h u hu).symm
  exact tendsto_nhds_unique h1 h2

theorem core (X : M2 → M2) (hX : ContinuousAt X 0)
    (hh : ∀ A B : M2, τ ((A * B) * X (A * B) + X (A * B) * (A * B)) =
      τ ((B * A) * X (B * A) + X (B * A) * (B * A)))
    (htr : (X 0).trace = 0) : X 0 = 0 := by
  have hcont : ∀ (E : M2) (i j : Fin 2), ContinuousAt (fun u : ℝ => X (u • E) i j) 0 := by
    intro E i j
    have h1 : ContinuousAt (fun u : ℝ => u • E) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have h2 : ContinuousAt X ((0 : ℝ) • E) := by rw [zero_smul]; exact hX
    have h3 : ContinuousAt (fun u : ℝ => X (u • E)) 0 :=
      ContinuousAt.comp (g := X) (f := fun u : ℝ => u • E) h2 h1
    exact ContinuousAt.comp (g := ⇑(ent i j)) (f := fun u : ℝ => X (u • E))
      (ent i j).continuous.continuousAt h3
  have hoff : ∀ i j : Fin 2, i ≠ j → X 0 j i = 0 := by
    intro i j hij
    have := lim_zero (fun u : ℝ => X (u • Matrix.single i j (1 : ℝ)) j i) (hcont _ j i) (by
      intro u hu
      have h1 := hh (u • Matrix.single i i (1 : ℝ)) (Matrix.single i j (1 : ℝ))
      have e1 : (u • Matrix.single i i (1 : ℝ)) * (Matrix.single i j (1 : ℝ)) =
          u • Matrix.single i j (1 : ℝ) := by
        rw [smul_mul_assoc, Matrix.single_mul_single_same, mul_one]
      have e2 : (Matrix.single i j (1 : ℝ)) * (u • Matrix.single i i (1 : ℝ)) = (0 : M2) := by
        rw [mul_smul_comm, Matrix.single_mul_single_of_ne (h := Ne.symm hij), smul_zero]
      rw [e1, e2, τ_apply, tr_single, τ_apply] at h1
      simp only [zero_mul, mul_zero, add_zero, Matrix.trace_zero] at h1
      have : 2 * u ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_left this)
    simpa using this
  have hdiag : X 0 0 0 - X 0 1 1 = 0 := by
    have hc : ContinuousAt (fun u : ℝ => X (u • Matrix.single 0 0 (1 : ℝ)) 0 0 -
        X (u • Matrix.single 1 1 (1 : ℝ)) 1 1) 0 := (hcont _ 0 0).sub (hcont _ 1 1)
    have := lim_zero _ hc (by
      intro u hu
      have h1 := hh (u • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ))
        (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ))
      have e1 : (u • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)) *
          (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ)) = u • Matrix.single 0 0 (1 : ℝ) := by
        rw [smul_mul_assoc, Matrix.single_mul_single_same, mul_one]
      have e2 : (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ)) *
          (u • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)) = u • Matrix.single 1 1 (1 : ℝ) := by
        rw [mul_smul_comm, Matrix.single_mul_single_same, mul_one]
      rw [e1, e2, τ_apply, tr_single, τ_apply, tr_single] at h1
      have h2 : 2 * u * (X (u • Matrix.single 0 0 (1 : ℝ)) 0 0 -
          X (u • Matrix.single 1 1 (1 : ℝ)) 1 1) = 0 := by linarith
      have : 2 * u ≠ 0 := by positivity
      exact (mul_eq_zero.mp h2).resolve_left this)
    simpa using this
  have h01 := hoff 0 1 (by decide)
  have h10 := hoff 1 0 (by decide)
  rw [Matrix.trace, Fin.sum_univ_two] at htr
  simp only [Matrix.diag_apply] at htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

noncomputable def f : M2 → ℝ := fun A => τ (A * A)

theorem f_deriv (A v : M2) : fderiv ℝ f A v = τ (A * v + v * A) := by
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) A).mul' (hasFDerivAt_id (𝕜 := ℝ) A)
  have h2 := τ.hasFDerivAt.comp A h1
  have h3 : fderiv ℝ f A = _ := h2.fderiv
  rw [h3]
  rfl

theorem f_inv : Invariant (n := 1) f := by
  refine ⟨τ.contDiff.comp (contDiff_id.mul contDiff_id), fun A B => ?_⟩
  show Matrix.trace (A * B * (A * B)) = Matrix.trace (B * A * (B * A))
  rw [mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem g_inv : Invariant (n := 1) (⇑τ) :=
  ⟨τ.contDiff, fun A B => Matrix.trace_mul_comm A B⟩

theorem aux (form : SymplecticForm 1)
    (hinv : ∀ f g : Mat 1 → ℝ, Invariant f → Invariant g → Invariant (poissonBracket form f g)) :
    False := by
  have hflat : ∀ A : M2, form.flat A ((form.equiv A).symm τ) = τ :=
    fun A => (form.equiv A).apply_symm_apply τ
  have e1 : ∀ A : M2, ContinuousLinearEquiv.toContinuousLinearMap (form.equiv A) =
      form.flat A := fun A => ContinuousLinearMap.ext fun v => rfl
  have hc : ContinuousAt (fun A : M2 => ContinuousLinearMap.inverse (form.flat A)) 0 := by
    have h1 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (form.equiv (0 : M2))).continuousAt
    rw [e1 0] at h1
    exact ContinuousAt.comp (f := form.flat) h1 form.smooth.continuous.continuousAt
  have hXeq : (fun A : M2 => ((form.equiv A).symm τ : M2)) =
      fun A : M2 => ContinuousLinearMap.inverse (form.flat A) τ := by
    funext A
    rw [← e1 A, ContinuousLinearMap.inverse_equiv]
    rfl
  have hX : ContinuousAt (fun A : M2 => ((form.equiv A).symm τ : M2)) 0 := by
    rw [hXeq]
    exact hc.clm_apply continuousAt_const
  have hpb : ∀ A : M2, poissonBracket form f (⇑τ) A =
      τ (A * (form.equiv A).symm τ + (form.equiv A).symm τ * A) := by
    intro A
    exact (congrArg (fun L : M2 →L[ℝ] ℝ => fderiv ℝ f A ((form.equiv A).symm L))
      (τ.fderiv (x := A))).trans (f_deriv A _)
  have hI := (hinv f (⇑τ) f_inv g_inv).2
  have hzero := core (fun A : M2 => ((form.equiv A).symm τ : M2)) hX
    (fun A B => by
      have := hI A B
      rw [hpb, hpb] at this
      exact this)
    (by
      have h1 := form.alternating 0 ((form.equiv 0).symm τ)
      rw [hflat] at h1
      exact h1)
  have h3 : (form.equiv (0 : M2)).symm τ = (0 : M2) := hzero
  have h2 : (0 : M2 →L[ℝ] ℝ) = τ := by
    have := hflat 0
    rw [h3, map_zero] at this
    exact this
  have h4 : (0 : M2 →L[ℝ] ℝ) 1 = τ 1 := by rw [← h2]
  rw [τ_apply] at h4
  simp [Matrix.trace] at h4

end OMA.W254f

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244453.main) := by
  intro h
  obtain ⟨form, hform⟩ := h 1 one_pos
  exact OMA.W254f.aux form hform
