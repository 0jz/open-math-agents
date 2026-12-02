import OMAStatements.S_mo_499861
import Mathlib

namespace W254So

abbrev B {n : ℕ} (i j : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.single i j 1 - Matrix.single j i 1

lemma bracket {n : ℕ} (i j : Fin (n + 1)) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    B 0 i * B 0 j - B 0 j * B 0 i = - B i j := by
  simp [B, Matrix.sub_mul, Matrix.mul_sub, hi, hj, hij, Ne.symm hi, Ne.symm hj, Ne.symm hij]
  abel

end W254So

theorem OMA.solution : type_of% @OMA.S_mo_499861.main := by
  intro n
  let i1 : LieRing (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := LieRing.ofAssociativeRing
  let i2 : LieAlgebra ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := LieAlgebra.ofAssociativeAlgebra
  set L := @LieSubalgebra.lieSpan ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) _
      LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
      {X | ∃ k : Fin (n + 1), k ≠ 0 ∧ X = Matrix.single 0 k 1 - Matrix.single k 0 1} with hL
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro X ⟨k, -, rfl⟩
    rw [SetLike.mem_coe, LieAlgebra.Orthogonal.mem_so]
    simp [Matrix.transpose_sub, Matrix.transpose_single]
  · have gen : ∀ k : Fin (n + 1), k ≠ 0 → W254So.B 0 k ∈ L := fun k hk =>
      LieSubalgebra.subset_lieSpan ⟨k, hk, rfl⟩
    have hB : ∀ i j : Fin (n + 1), W254So.B i j ∈ L := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [W254So.B]
      by_cases hi : i = 0
      · subst hi; exact gen j (Ne.symm hij)
      by_cases hj : j = 0
      · subst hj
        have : W254So.B i 0 = - W254So.B 0 i := by simp [W254So.B]
        rw [this]; exact L.neg_mem (gen i hi)
      have h := L.lie_mem (gen i hi) (gen j hj)
      rw [Ring.lie_def, W254So.bracket i j hi hj hij] at h
      simpa using L.neg_mem h
    intro A hA
    rw [LieAlgebra.Orthogonal.mem_so] at hA
    have hdec : A = ∑ i, ∑ j, (A i j / 2) • W254So.B i j := by
      ext a b
      have hab : A b a = -A a b := by
        have := congrFun (congrFun hA a) b
        simpa using this
      simp [W254So.B, Matrix.sum_apply, Matrix.single_apply, mul_sub, Finset.sum_sub_distrib, ite_and]
      rw [hab]; ring
    rw [hdec]
    exact L.sum_mem fun i _ => L.sum_mem fun j _ => L.smul_mem _ (hB i j)
