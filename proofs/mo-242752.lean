import OMAStatements.S_mo_242752

open scoped BigOperators
open OMA.S_mo_242752

lemma OMA.mo242752_gram {P ι : Type*} [Fintype P] [DecidableEq P]
    (A : ι → Finset P) :
    let M : Matrix P ι ℝ := Matrix.of (fun p i => indicatorVector (A i) p)
    (intersectionMatrix A).map (Int.castRingHom ℝ) = M.transpose * M := by
  dsimp only
  ext i j
  simp only [Matrix.map_apply, intersectionMatrix, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  change (((A i ∩ A j).card : ℤ) : ℝ) = _
  rw [Int.cast_natCast]
  calc
    ((A i ∩ A j).card : ℝ) = ∑ p : P, if p ∈ A i ∩ A j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun p => p ∈ A i ∩ A j) = A i ∩ A j := by
        ext p
        simp
      rw [hf]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hi : p ∈ A i <;> by_cases hj : p ∈ A j <;>
        simp [indicatorVector, Finset.mem_inter, hi, hj]

theorem OMA.solution : type_of% @OMA.S_mo_242752.main := by
  intro P _ _ _ ι _ _ A _ _
  let M : Matrix P ι ℝ := Matrix.of (fun p i => indicatorVector (A i) p)
  have hgram : (intersectionMatrix A).map (Int.castRingHom ℝ) = M.transpose * M :=
    OMA.mo242752_gram A
  have hdet : ((intersectionMatrix A).det : ℝ) = (M.transpose * M).det := by
    change (Int.castRingHom ℝ) (intersectionMatrix A).det = _
    rw [RingHom.map_det]
    change ((intersectionMatrix A).map (Int.castRingHom ℝ)).det = _
    rw [hgram]
  have hLI : LinearIndependent ℝ M.col ↔ LinearIndependent ℝ (M.transpose * M).col := by
    rw [← Matrix.mulVec_injective_iff (M := M),
      ← Matrix.mulVec_injective_iff (M := M.transpose * M)]
    change Function.Injective M.mulVecLin ↔ Function.Injective (M.transpose * M).mulVecLin
    rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot,
      Matrix.ker_mulVecLin_transpose_mul_self]
  change LinearIndependent ℝ M.col ↔ _
  rw [hLI, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, ← hdet]
  exact_mod_cast Iff.rfl
