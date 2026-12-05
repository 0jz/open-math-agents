import OMAStatements.S_mo_156684

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace OMA.RowMoment156684

theorem row_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (x : Ω → Fin n → ℂ) (a : Fin n → ℂ)
    (hint : ∀ j k, Integrable (fun ω => x ω j * conj (x ω k)) μ)
    (hmom : ∀ j k, (∫ ω, x ω j * conj (x ω k) ∂μ) = if j = k then 1 else 0) :
    (∫ ω, ‖∑ j, a j * x ω j‖ ^ 2 ∂μ) = ∑ j, ‖a j‖ ^ 2 := by
  let f (j k : Fin n) (ω : Ω) := (a j * conj (a k)) * (x ω j * conj (x ω k))
  have hf (j k : Fin n) : Integrable (f j k) μ := (hint j k).const_mul _
  have he (ω : Ω) : Complex.ofReal (‖∑ j, a j * x ω j‖ ^ 2) = ∑ j, ∑ k, f j k ω := by
    rw [Complex.sq_norm, ← Complex.mul_conj, Finset.sum_mul]
    simp only [map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    dsimp [f]
    ring
  have hrow (j : Fin n) : Integrable (fun ω => ∑ k, f j k ω) μ := by
    first | exact integrable_finsetSum _ (fun k _ => hf j k) | exact integrable_finset_sum _ (fun k _ => hf j k)
  have hsum (j : Fin n) : (∫ ω, ∑ k, f j k ω ∂μ) = ∑ k, ∫ ω, f j k ω ∂μ := by
    first | exact integral_finsetSum _ (fun k _ => hf j k) | exact integral_finset_sum _ (fun k _ => hf j k)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  calc
    (∫ ω, ∑ j, ∑ k, f j k ω ∂μ) = ∑ j, ∫ ω, ∑ k, f j k ω ∂μ := by
      first | exact integral_finsetSum _ (fun j _ => hrow j) | exact integral_finset_sum _ (fun j _ => hrow j)
    _ = ∑ j, ∑ k, ∫ ω, f j k ω ∂μ := by simp only [hsum]
    _ = Complex.ofReal (∑ j, ‖a j‖ ^ 2) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [f, integral_const_mul, hmom, mul_ite, mul_one, mul_zero]
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

end OMA.RowMoment156684

theorem OMA.solution : type_of% @OMA.S_mo_156684.main := by
  intro Ω _ μ _ n x G _ _ hint hmom i
  simpa only [Matrix.mulVec, dotProduct] using
    OMA.RowMoment156684.row_moment μ x (fun j => (1 - G) i j) hint hmom
