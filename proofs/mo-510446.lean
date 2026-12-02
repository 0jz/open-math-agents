import OMAStatements.S_mo_510446
import Mathlib

namespace OMA.S_mo_510446

private lemma w_main :
    ∀ U ∈ Matrix.unitaryGroup (Fin 3) ℂ, ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (trunc U * (trunc U).conjTranspose).mulVec v = v := by
  intro U hU
  have hUU : U * U.conjTranspose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  let u : Fin 2 → ℂ := fun i => U (Fin.castSucc i) 2
  have hblock : ∀ i j : Fin 2,
      (trunc U * (trunc U).conjTranspose) i j + u i * star (u j) =
        if i = j then 1 else 0 := fun i j => by
    have hent := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ =>
      M (Fin.castSucc i) (Fin.castSucc j)) hUU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_three, Fin.castSucc_inj] at hent
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, trunc, u]
    simpa [add_assoc] using hent
  have hmul : ∀ v : Fin 2 → ℂ,
      (star (u 0) * v 0 + star (u 1) * v 1 = 0) →
      (trunc U * (trunc U).conjTranspose).mulVec v = v := by
    intro v horth
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · change (trunc U * (trunc U).conjTranspose) 0 0 * v 0 +
          (trunc U * (trunc U).conjTranspose) 0 1 * v 1 = v 0
      have h0 := hblock 0 0
      have h1 := hblock 0 1
      simp only [↓reduceIte] at h0
      have hne : (0 : Fin 2) ≠ 1 := by decide
      rw [if_neg hne] at h1
      linear_combination v 0 * h0 + v 1 * h1 - u 0 * horth
    · change (trunc U * (trunc U).conjTranspose) 1 0 * v 0 +
          (trunc U * (trunc U).conjTranspose) 1 1 * v 1 = v 1
      have h0 := hblock 1 0
      have h1 := hblock 1 1
      simp only [↓reduceIte] at h1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      rw [if_neg hne] at h0
      linear_combination v 0 * h0 + v 1 * h1 - u 1 * horth
  by_cases hu : u 0 = 0 ∧ u 1 = 0
  · refine ⟨![1, 0], ?_, hmul ![1, 0] (by simp [hu.1, hu.2])⟩
    intro h0
    have := congrFun h0 0
    simp at this
  · let v : Fin 2 → ℂ := ![star (u 1), -star (u 0)]
    refine ⟨v, ?_, hmul v (by dsimp only [v]; simp; ring)⟩
    intro h0
    have hv0 : star (u 1) = 0 := by simpa [v] using congrFun h0 0
    have hv1 : -star (u 0) = 0 := by simpa [v] using congrFun h0 1
    apply hu
    exact ⟨star_eq_zero.mp (neg_eq_zero.mp hv1), star_eq_zero.mp hv0⟩

end OMA.S_mo_510446

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := OMA.S_mo_510446.w_main
