import OMAStatements.S_arxiv_2010_01759
import Mathlib

open PowerSeries OMA.S_arxiv_2010_01759
open scoped BigOperators

private lemma cancelLevel {G : Type*} [Group G] (u : G) (r j : ℕ) :
    u ^ r * u ^ (-(↑(r+j) : ℤ)) = u ^ (-(j : ℤ)) := by
  rw [← zpow_natCast, ← zpow_add]
  congr 1
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s hs γ
  apply Finset.prod_congr rfl
  intro j hj
  apply congrArg (integerCoeff (γ j))
  unfold kSeries
  rw [← mul_assoc]
  apply congrArg (fun t => t * _)
  exact congrArg Units.val (cancelLevel (loweringUnit (MvPolynomial (Fin n) ℤ)) r j.val)
