import OMAStatements.S_mo_156684
import Mathlib

open MeasureTheory ProbabilityTheory ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_156684.main := by
  intro Ω _ μ _ n x G _ _ hint hcov i
  set M : Matrix (Fin n) (Fin n) ℂ := 1 - G with hM
  have hpt : ∀ ω, ‖(M.mulVec (x ω)) i‖ ^ 2 =
      (∑ j, ∑ k, (M i j * conj (M i k)) * (x ω j * conj (x ω k))).re := by
    intro ω
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    congr 1
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hI : ∀ j k, Integrable (fun ω => (M i j * conj (M i k)) * (x ω j * conj (x ω k))) μ :=
    fun j k => (hint j k).const_mul _
  have hS : Integrable (fun ω => ∑ j, ∑ k, (M i j * conj (M i k)) * (x ω j * conj (x ω k))) μ :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hI j k
  simp_rw [hpt]
  have hre : (∫ ω, (∑ j, ∑ k, (M i j * conj (M i k)) * (x ω j * conj (x ω k))).re ∂μ) =
      (∫ ω, ∑ j, ∑ k, (M i j * conj (M i k)) * (x ω j * conj (x ω k)) ∂μ).re := integral_re hS
  rw [hre, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hI j k)]
  simp_rw [integral_finsetSum _ (fun k _ => hI _ k), integral_const_mul, hcov]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
