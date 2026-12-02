import OMAStatements.S_mo_173195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have h : (fun n : ℕ => (1:ℝ)^(n*(n+1)/2) *
      (∏ i ∈ Finset.range n, (1+(1:ℝ)^(i+1))) * u^n) = fun n => (2*u)^n := by
    funext n
    simp only [one_pow, one_mul]
    rw [Finset.prod_congr rfl (fun _ _ => (by norm_num : (1:ℝ)+1 = 2)), Finset.prod_const,
      Finset.card_range, mul_pow]
  rw [h]
  exact hasSum_geometric_of_norm_lt_one hu
