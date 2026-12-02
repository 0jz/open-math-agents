import OMAStatements.S_mo_451450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451450.main := by
  intro n
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.pi Set.univ
    (fun _ : Fin n => Set.Icc (-1 : ℤ) 1))
    (fun _ => Set.Finite.pi (fun _ => Set.finite_Icc (-1 : ℤ) 1)))
  intro A hA
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i j
  have h1 := congrFun (congrFun hA.1 i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
  have h2 : A i j * A i j ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun k => A i k * A i k)
      (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
  constructor <;> nlinarith
