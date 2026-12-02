import OMAStatements.S_mo_427719
import Mathlib

open Finset Polynomial OMA.S_mo_427719

private lemma entry_eq_zero_of_le (a : ℕ → ℂ) : ∀ j k : ℕ, k ≤ j → entry a j k = 0 := by
  intro j
  induction j with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [entry]
  | succ j ih =>
    intro k hk
    simp only [entry]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [ih m (by omega), mul_zero]

private lemma descPochhammer_map_eval (j : ℕ) (x : ℂ) :
    ((descPochhammer ℤ j).map (Int.castRingHom ℂ)).eval x =
      (descPochhammer ℂ j).eval x := by
  rw [descPochhammer_map]

private lemma descPochhammer_eval_add_one (j : ℕ) (x : ℂ) :
    (descPochhammer ℂ (j + 1)).eval (x + 1) =
      (descPochhammer ℂ (j + 1)).eval x + (j + 1 : ℂ) * (descPochhammer ℂ j).eval x := by
  induction j with
  | zero =>
    simp [descPochhammer_one]
  | succ j ih =>
    rw [descPochhammer_succ_eval (j + 1) (x + 1), descPochhammer_succ_eval (j + 1) x, ih,
      descPochhammer_succ_eval j x]
    push_cast
    ring

private lemma binomialPolynomial_eval_add_one (j : ℕ) (x : ℂ) :
    (binomialPolynomial (j + 1)).eval (x + 1) =
      (binomialPolynomial (j + 1)).eval x + (binomialPolynomial j).eval x := by
  unfold binomialPolynomial
  simp only [eval_mul, eval_C, descPochhammer_map_eval, descPochhammer_eval_add_one]
  have hfac : ((j + 1).factorial : ℂ) = (j + 1 : ℂ) * (j.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hj1 : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hfj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [hfac]
  field_simp [hj1, hfj]

private lemma natDegree_binomialPolynomial_le (j : ℕ) :
    (binomialPolynomial j).natDegree ≤ j := by
  unfold binomialPolynomial
  rw [descPochhammer_map]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  have hdeg : (descPochhammer ℂ j).natDegree ≤ j := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right]
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      have hlin : (X - (k : Polynomial ℂ)).natDegree ≤ 1 := by
        rw [← Polynomial.C_eq_natCast]
        exact Polynomial.natDegree_X_sub_C_le _
      omega
  exact hdeg

theorem OMA.solution : type_of% @OMA.S_mo_427719.main := by
  intro a _
  let P : ℕ → Polynomial ℂ := fun n =>
    ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j
  refine ⟨P, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · simp [P, entry, binomialPolynomial]
  · intro n hn
    simp only [P, Polynomial.eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_eq_zero fun j _ => ?_
    cases j with
    | zero =>
      have hn1 : n ≠ 1 := by omega
      simp [entry, hn1]
    | succ k =>
      simp [binomialPolynomial, descPochhammer_ne_zero_eval_zero (R := ℂ) (Nat.succ_ne_zero k)]
  · intro n
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    exact le_trans (natDegree_binomialPolynomial_le j) (by omega)
  · intro n hn x
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have hdiff : (P (m + 1)).eval (x + 1) - (P (m + 1)).eval x =
        ∑ k ∈ range (m + 1), bell a (m + 1) k * (P k).eval x := by
      simp only [P, Polynomial.eval_finsetSum, eval_mul, eval_C, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ']
      have h0 : entry a 0 (m + 1) * (binomialPolynomial 0).eval (x + 1) -
          entry a 0 (m + 1) * (binomialPolynomial 0).eval x = 0 := by
        simp [binomialPolynomial]
      rw [h0, add_zero]
      have hterm : ∀ j ∈ range m,
          entry a (j + 1) (m + 1) * (binomialPolynomial (j + 1)).eval (x + 1) -
          entry a (j + 1) (m + 1) * (binomialPolynomial (j + 1)).eval x =
          ∑ k ∈ range (m + 1), bell a (m + 1) k *
            (entry a j k * (binomialPolynomial j).eval x) := by
        intro j _
        rw [binomialPolynomial_eval_add_one, mul_add, add_sub_cancel_left]
        simp only [entry, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← Finset.mul_sum]
      congr 1
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : k ≤ m)) fun j hj hjk => ?_
      rw [Finset.mem_range] at hjk
      rw [entry_eq_zero_of_le a j k (by omega), zero_mul]
    linear_combination hdiff
