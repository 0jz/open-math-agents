import OMAStatements.S_mo_123085
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd _ hR l u
  have hmul : ∀ i : Fin n, (R *ᵥ (Matrix.diagonal d *ᵥ u)) i = (S *ᵥ u) i / d i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hR]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdi : d i ≠ 0 := ne_of_gt (hd i)
    have hdj : d j ≠ 0 := ne_of_gt (hd j)
    field_simp
  constructor <;> intro h <;> ext i
  · have hi := congrFun h i
    rw [hmul i] at hi
    simp only [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul] at hi ⊢
    have hdi : d i ≠ 0 := ne_of_gt (hd i)
    rw [div_eq_iff hdi] at hi
    linear_combination hi
  · have hi := congrFun h i
    rw [hmul i]
    simp only [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul] at hi ⊢
    have hdi : d i ≠ 0 := ne_of_gt (hd i)
    rw [div_eq_iff hdi]
    linear_combination hi
