import OMAStatements.S_mo_358038
import Mathlib

namespace OMA.W276

theorem perm2 (d b : ℝ) : (OMA.S_mo_358038.symmetricMatrix d b).permanent = d * d + b * b := by
  unfold Matrix.permanent
  rw [← Finset.sum_subset (s₁ := {1, Equiv.swap (0 : Fin 2) 1}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide)]
    simp [Fin.prod_univ_two, OMA.S_mo_358038.symmetricMatrix]
  · intro x _ hx
    exfalso
    revert hx
    revert x
    decide

theorem herm (d b : ℝ) : (OMA.S_mo_358038.symmetricMatrix d b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_358038.symmetricMatrix, Matrix.conjTranspose]

theorem ld (t : ℝ) : HasDerivAt (fun t : ℝ => Real.log (1 * 1 + t * t)) (2 * t / (1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 * 1 + t * t) (2 * t) t := by
    have e : (fun t : ℝ => 1 * 1 + t * t) = fun t => 1 + t ^ 2 := by funext t; ring
    rw [e]
    simpa using ((hasDerivAt_pow 2 t).const_add 1)
  have h2 := h1.log (by nlinarith [sq_nonneg t])
  convert h2 using 1
  ring

theorem ld2 (t : ℝ) : HasDerivAt (fun t : ℝ => Real.log (t * t + 1 * 1)) (2 * t / (1 + t ^ 2)) t := by
  have := ld t
  convert this using 2
  ring_nf

end OMA.W276

theorem OMA.solution : type_of% @OMA.S_mo_358038.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (OMA.W276.herm 1 t) ?_
    intro x
    simp [OMA.S_mo_358038.symmetricMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1), ht.1, ht.2,
      mul_nonneg (by linarith [ht.1] : (0:ℝ) ≤ 1 + t) (sq_nonneg (x 0 + x 1)),
      mul_nonneg (by linarith [ht.2] : (0:ℝ) ≤ 1 - t) (sq_nonneg (x 0 - x 1))]
  · simp only [OMA.W276.perm2]
    have hd : deriv (fun t : ℝ => Real.log (1 * 1 + t * t)) = fun t => 2 * t / (1 + t ^ 2) :=
      funext fun t => (OMA.W276.ld t).deriv
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) ?_ ?_ ?_
    · exact fun t _ => (OMA.W276.ld t).continuousAt.continuousWithinAt
    · exact fun t _ => (OMA.W276.ld t).differentiableAt.differentiableWithinAt
    · rw [hd, interior_Icc]
      intro a ha b hb hab
      simp only
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (by nlinarith [ha.1, ha.2, hb.1, hb.2] : (0:ℝ) ≤ 1 - a * b)]
  · intro t ht
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (OMA.W276.herm t 1) ?_
    intro x
    simp [OMA.S_mo_358038.symmetricMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have ht' : (1:ℝ) ≤ t := ht
    nlinarith [sq_nonneg (x 0 + x 1), mul_nonneg (sub_nonneg.2 ht') (sq_nonneg (x 0)),
      mul_nonneg (sub_nonneg.2 ht') (sq_nonneg (x 1))]
  · simp only [OMA.W276.perm2]
    have hd : deriv (fun t : ℝ => Real.log (t * t + 1 * 1)) = fun t => 2 * t / (1 + t ^ 2) :=
      funext fun t => (OMA.W276.ld2 t).deriv
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici _) ?_ ?_ ?_
    · exact fun t _ => (OMA.W276.ld2 t).continuousAt.continuousWithinAt
    · exact fun t _ => (OMA.W276.ld2 t).differentiableAt.differentiableWithinAt
    · rw [hd, interior_Ici]
      intro a ha b hb hab
      simp only
      have ha' : (1:ℝ) < a := ha
      have hb' : (1:ℝ) < b := hb
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (by nlinarith : (0:ℝ) ≤ a * b - 1)]
