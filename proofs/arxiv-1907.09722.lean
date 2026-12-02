import OMAStatements.S_arxiv_1907_09722
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  unfold OMA.S_arxiv_1907_09722.starNearChromatic
  rw [Finset.sum_powerset_apply_card (fun r => C (((-1 : ℚ) ^ r + 1) / 2) * X (r + 1) * X 1 ^ (m - r)), Finset.sum_filter]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : Even r
  · norm_num [h, h.neg_one_pow, nsmul_eq_mul, mul_assoc]
  · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]
