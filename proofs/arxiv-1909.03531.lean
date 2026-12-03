import OMAStatements.S_arxiv_1909_03531
import Mathlib

private lemma detDiff {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I] (M : Matrix I I (Polynomial R)) : (Polynomial.derivative M.det).eval 0 = ∑ j, (Matrix.of fun i k => if k = j then (Polynomial.derivative (M i k)).eval 0 else (M i k).eval 0).det := by
  classical
  simp only [Matrix.det_apply', Polynomial.derivative_sum, Polynomial.eval_finsetSum, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Polynomial.derivative_mul]
  simp [Polynomial.derivative_prod_finset, Finset.mul_sum]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp [Polynomial.eval_prod]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  simp [Finset.ne_of_mem_erase hk]

open OMA.S_arxiv_1909_03531
private lemma oneTerm {R : Type*} [CommRing R] {n : ℕ} (x θ : Fin n → R) (a : ℕ) (j : Fin n) :
    (Matrix.of fun i k => if k = j then (Polynomial.derivative (hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X) (fun i => Polynomial.C (θ i)) a i k)).eval 0 else (hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X) (fun i => Polynomial.C (θ i)) a i k).eval 0).det =
    if j.val = a+1 then (a+1 : ℕ) * (hookMatrix x θ (a+1)).det else 0 := by
  classical
  let e := exponent a j.val
  let u := fun i => x i ^ (e-1)
  let A := hookMatrix x θ a
  have h : (Matrix.of fun i k => if k = j then (Polynomial.derivative (hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X) (fun i => Polynomial.C (θ i)) a i k)).eval 0 else (hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X) (fun i => Polynomial.C (θ i)) a i k).eval 0) = A.updateCol j ((e : R) • u) := by
    ext i k
    by_cases hk : k = j
    · subst k
      by_cases hz : j.val = 0
      · simp [Matrix.updateCol, hookMatrix, hz, e, exponent]
      · simp [Matrix.updateCol, hookMatrix, hz, e, u, Polynomial.derivative_pow, mul_comm]
    · by_cases hz : k.val = 0 <;> simp [Matrix.updateCol, hk, A, hookMatrix, hz]
  rw [h, Matrix.det_updateCol_smul]
  by_cases hj : j.val = a+1
  · simp only [hj, if_true]
    have he : e = a+1 := by simp [e, exponent, hj]
    rw [he]
    congr 2
    ext i k
    by_cases hk : k = j
    · subst k
      simp [Matrix.updateCol, u, he, hookMatrix, exponent, hj]
    · have hn : k.val ≠ a+1 := fun hh => hk (Fin.ext (hh.trans hj.symm))
      simp [Matrix.updateCol, hk, A, hookMatrix, exponent, show (k.val ≤ a+1) ↔ k.val ≤ a by omega]
  · simp only [if_neg hj]
    by_cases he : e = 0
    · simp [he]
    · let k : Fin n := ⟨j.val-1, by have := j.isLt; omega⟩
      have hh : 1 < j.val := by unfold e exponent at he; split at he <;> omega
      have hn : k ≠ j := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
      rw [Matrix.det_zero_of_column_eq hn, mul_zero]
      intro i
      have hk : k.val ≠ 0 := by dsimp [k]; omega
      have hex : exponent a k.val = e-1 := by unfold e exponent; dsimp [k]; split <;> split <;> omega
      simp [Matrix.updateCol, hn, A, hookMatrix, hk, hex, u]

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main := by
  classical
  intro n a x θ
  dsimp only
  rw [detDiff]
  simp_rw [oneTerm]
  split_ifs with h
  · let j : Fin n := ⟨a.val+1, h⟩
    have hj : ∀ k : Fin n, k.val = a.val+1 ↔ k = j := fun k => ⟨fun hh => Fin.ext hh, fun hh => congrArg Fin.val hh⟩
    simp_rw [hj]
    simp
  · apply Finset.sum_eq_zero
    intro j _
    simp [show j.val ≠ a.val+1 by have := j.isLt; omega]
