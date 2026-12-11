import OMAStatements.S_mo_10449
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  intro A B _ _ _ _ _ _
  have : Finite B := Module.finite_of_finite A
  have : Fintype B := Fintype.ofFinite B
  classical
  set q : B[X] := ∏ b : B, (X - C b) with hq
  have hqm : q.Monic := Polynomial.monic_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)
  have hqdeg : q.natDegree = Fintype.card B := by
    rw [hq, Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)]
    simp
  have hcard : 1 < Fintype.card B := Fintype.one_lt_card
  refine ⟨q + 1, ?_, ?_⟩
  · apply hqm.add_of_left
    rw [Polynomial.degree_one]
    rw [Polynomial.degree_eq_natDegree hqm.ne_zero, hqdeg]
    exact_mod_cast (by omega : 0 < Fintype.card B)
  · intro b
    have : q.eval b = 0 := by
      rw [hq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
    rw [Polynomial.eval_add, this, Polynomial.eval_one, zero_add]
    exact one_ne_zero
