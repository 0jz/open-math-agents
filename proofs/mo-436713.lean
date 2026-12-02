import OMAStatements.S_mo_436713
import Mathlib

open Matrix in
theorem W246_tri {n : ℕ} (l : List (Matrix (Fin n) (Fin n) ℝ))
    (h : ∀ M ∈ l, BlockTriangular M id ∧ ∀ j, 0 ≤ M j j) :
    BlockTriangular l.prod id ∧ ∀ j, 0 ≤ l.prod j j := by
  induction l with
  | nil =>
    refine ⟨blockTriangular_one, fun j => ?_⟩
    simp
  | cons M l ih =>
    have hM := h M (by simp)
    have hl := ih (fun N hN => h N (by simp [hN]))
    refine ⟨?_, fun j => ?_⟩
    · rw [List.prod_cons]; exact hM.1.mul hl.1
    · rw [List.prod_cons, mul_apply]
      rw [Finset.sum_eq_single j]
      · exact mul_nonneg (hM.2 j) (hl.2 j)
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [hM.1 (show id k < id j from hlt), zero_mul]
        · rw [hl.1 (show id j < id k from hgt), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj

open Matrix in
theorem W246_conj {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (w : List (Fin m)) :
    (w.map fun i => (P : Matrix _ _ ℝ) * A i * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)).prod =
      (P : Matrix _ _ ℝ) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    have h1 : (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * (P : Matrix _ _ ℝ) = 1 := by
      simp
    calc (P : Matrix _ _ ℝ) * A i * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) *
          ((P : Matrix _ _ ℝ) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ))
        = (P : Matrix _ _ ℝ) * A i * ((↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) *
          (P : Matrix _ _ ℝ)) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

open Matrix in
open scoped Kronecker in
theorem W246_kron {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (w : List (Fin m)) :
    (w.map fun i => A i ⊗ₖ (A i).map star).prod =
      (w.map A).prod ⊗ₖ ((w.map A).prod).map (starRingEnd ℂ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      Matrix.map_mul, ← Matrix.mul_kronecker_mul]
    rfl

open Matrix in
theorem W246_trace_map {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (X.map (starRingEnd ℂ)).trace = starRingEnd ℂ X.trace := by
  simp [Matrix.trace, map_sum]

open Matrix in
open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_436713.main := by
  refine ⟨?_, ?_⟩
  · intro m n A P hA w
    have key := W246_tri (w.map fun i => (P : Matrix _ _ ℝ) * A i *
      (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)) (by
        intro M hM
        rw [List.mem_map] at hM
        obtain ⟨i, _, rfl⟩ := hM
        exact hA i)
    rw [W246_conj] at key
    have htr : ((P : Matrix _ _ ℝ) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)).trace
        = ((w.map A).prod).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp
    rw [← htr]
    exact Finset.sum_nonneg (fun j _ => key.2 j)
  · intro m n A w
    simp only
    rw [W246_kron, Matrix.trace_kronecker, W246_trace_map, Complex.mul_conj]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact Complex.normSq_nonneg _
