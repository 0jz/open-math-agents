import OMAStatements.S_mo_84165
import Mathlib

open MvPolynomial OMA.S_mo_84165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  let z : Fin 5 → ℂ := fun _ => 1
  have hz : z ≠ 0 := by
    intro e
    have := congrFun e 0
    norm_num [z] at this
  obtain ⟨i, hi⟩ := h (-1) (by norm_num) z hz (by norm_num [F, z, map_sum, map_prod])
  apply hi
  fin_cases i <;> simp [F, z, pderiv, Fin.sum_univ_succ, Fin.prod_univ_succ,
    Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply] <;> norm_num [F, z]
