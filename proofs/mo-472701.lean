import OMAStatements.S_mo_472701
import Mathlib


namespace W204x472701

open OMA.S_mo_472701

lemma prod_mono {n : ℕ} (p : Fin n → (Fin n →₀ ℕ)) (w : Fin n → ℕ) (s : Finset (Fin n)) :
    ∏ v ∈ s, MvPolynomial.monomial (R := ℕ) (p v) (w v) =
      MvPolynomial.monomial (∑ v ∈ s, p v) (∏ v ∈ s, w v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul]

lemma coeff_eq {n d : ℕ} (e : ℕ) (stubs loops : Bool) (weight : Fin n → Row n d → ℕ) :
    coefficient e stubs loops weight =
      ∑ g ∈ tables n d e stubs loops, ∏ v, weight v (g v) := by
  unfold coefficient tables
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [prod_mono, MvPolynomial.coeff_monomial]

end W204x472701

theorem OMA.solution : type_of% @OMA.S_mo_472701.main := by
  intro n d e k _ stubs loops G hG
  have h1 : OMA.S_mo_472701.coefficient (n := n) (d := d) e stubs loops (fun _ _ => 1) = G.card := by
    rw [W204x472701.coeff_eq]
    simp [G]
  have h2 : (∑ f : Fin k ↪ Fin n, OMA.S_mo_472701.coefficient (d := d) e stubs loops
        (OMA.S_mo_472701.mark f)) =
      ∑ g ∈ G, ∑ f : Fin k ↪ Fin n,
        ∏ j, OMA.S_mo_472701.multiplicity (g (f j)) (f (j+1)) := by
    simp only [W204x472701.coeff_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun f _ => ?_))
    unfold OMA.S_mo_472701.mark
    calc ∏ v, ∏ j ∈ Finset.univ.filter (fun j => f j = v),
          OMA.S_mo_472701.multiplicity (g v) (f (j+1))
        = ∏ v, ∏ j ∈ Finset.univ.filter (fun j => f j = v),
          OMA.S_mo_472701.multiplicity (g (f j)) (f (j+1)) := by
          refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun j hj => ?_))
          rw [(Finset.mem_filter.mp hj).2]
      _ = ∏ j, OMA.S_mo_472701.multiplicity (g (f j)) (f (j+1)) :=
          Finset.prod_fiberwise _ _ _
  rw [h1, h2]
