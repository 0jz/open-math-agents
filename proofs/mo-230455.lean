import OMAStatements.S_mo_230455
import Mathlib

namespace HW230455

open Matrix OMA.S_mo_230455

lemma re_star_mul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma re_mul_star (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, re_star_mul]

/-- The squared Frobenius norm is the real part of `trace (Aᴴ * A)`. -/
lemma frob_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusSq A = (trace (Aᴴ * A)).re := by
  unfold frobeniusSq
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [re_star_mul]

/-- Unitary invariance of the squared Frobenius norm. -/
lemma frob_unitary {n : ℕ} (U V N : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    frobeniusSq (U * N * Vᴴ) = frobeniusSq N := by
  rw [frob_trace, frob_trace]
  have h : (U * N * Vᴴ)ᴴ * (U * N * Vᴴ) = V * (Nᴴ * N) * Vᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc V * (Nᴴ * Uᴴ) * (U * N * Vᴴ) = V * (Nᴴ * (Uᴴ * U) * N) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Nᴴ * N) * Vᴴ := by rw [hU, Matrix.mul_one]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

/-- Conjugating the difference into the eigenbases. -/
lemma key_decomp {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) (lams ν : Fin n → ℂ)
    (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ =
      U * (diagonal lams * (Uᴴ * V) - (Uᴴ * V) * diagonal ν) * Vᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · calc U * diagonal lams * Uᴴ = U * diagonal lams * Uᴴ * (V * Vᴴ) := by
          rw [hV, Matrix.mul_one]
      _ = U * (diagonal lams * (Uᴴ * V)) * Vᴴ := by simp only [Matrix.mul_assoc]
  · calc V * diagonal ν * Vᴴ = (U * Uᴴ) * V * diagonal ν * Vᴴ := by
          rw [hU, Matrix.one_mul]
      _ = U * ((Uᴴ * V) * diagonal ν) * Vᴴ := by simp only [Matrix.mul_assoc]

lemma frob_entries {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (lams ν : Fin n → ℂ) :
    frobeniusSq (diagonal lams * W - W * diagonal ν) =
      ∑ i, ∑ j, ‖lams i - ν j‖ ^ 2 * ‖W i j‖ ^ 2 := by
  unfold frobeniusSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ← mul_pow, ← norm_mul]
  congr 2
  ring

/-- The entrywise squared moduli of a unitary matrix form a doubly stochastic matrix. -/
lemma absSq_doublyStochastic {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    (Matrix.of fun i j => ‖W i j‖ ^ 2 : Matrix (Fin n) (Fin n) ℝ) ∈
      doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => by simp only [Matrix.of_apply]; positivity, fun i => ?_, fun j => ?_⟩
  · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) h2
    simp only [mul_apply, conjTranspose_apply, one_apply_eq, Complex.one_re,
      Complex.re_sum, re_mul_star] at h
    simpa only [Matrix.of_apply] using h
  · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M j j).re) h1
    simp only [mul_apply, conjTranspose_apply, one_apply_eq, Complex.one_re,
      Complex.re_sum, re_star_mul] at h
    simpa only [Matrix.of_apply] using h

/-- A linear functional on the Birkhoff polytope is at least its minimum over
permutation matrices. -/
lemma birkhoff_min {n : ℕ} (c : Fin n → Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P ∈ doublyStochastic ℝ (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), ∑ i, c i (π i) ≤ ∑ i, ∑ j, c i j * P i j := by
  obtain ⟨w, hw0, hw1, hwP⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  obtain ⟨π, -, hπ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) => ∑ i, c i (σ i)) Finset.univ_nonempty
  refine ⟨π, ?_⟩
  have hsum : ∑ i, ∑ j, c i j * P i j =
      ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, c i (σ i) := by
    calc ∑ i, ∑ j, c i j * P i j
        = ∑ i, ∑ j, ∑ σ : Equiv.Perm (Fin n), w σ * (if σ i = j then c i j else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← hwP, Matrix.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul]
          by_cases h : σ i = j
          · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h, mul_comm]
          · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ i, ∑ j, w σ * (if σ i = j then c i j else 0) := by
          refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
          exact Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, c i (σ i) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_ite_eq]
          simp
  rw [hsum]
  calc ∑ i, c i (π i) = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, c i (π i) := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, c i (σ i) :=
        Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (hπ σ (Finset.mem_univ σ)) (hw0 σ)

end HW230455

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_230455.main := by
  intro n U V lams ν hU hV
  obtain ⟨hU1, hU2⟩ := hU
  obtain ⟨hV1, hV2⟩ := hV
  have hW1 : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU2, Matrix.mul_one, hV1]
  have hW2 : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV2, Matrix.mul_one, hU1]
  obtain ⟨π, hπ⟩ := HW230455.birkhoff_min (fun i j => ‖lams i - ν j‖ ^ 2) _
    (HW230455.absSq_doublyStochastic (Uᴴ * V) hW1 hW2)
  refine ⟨π, ?_⟩
  rw [HW230455.key_decomp U V lams ν hU2 hV2, HW230455.frob_unitary _ _ _ hU1 hV1,
    HW230455.frob_entries]
  exact hπ
