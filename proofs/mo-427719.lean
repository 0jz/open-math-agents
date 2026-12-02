import OMAStatements.S_mo_427719

open Finset Polynomial OMA.S_mo_427719

private lemma entry_eq_zero_of_le (a : ℕ → ℂ) :
    ∀ j k : ℕ, k ≤ j → entry a j k = 0 := by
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
    have hm_le : m ≤ j := by rw [mem_range] at hm; omega
    rw [ih m hm_le, mul_zero]

private lemma bp_eval_zero {j : ℕ} (hj : 0 < j) :
    (binomialPolynomial j).eval 0 = 0 := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [binomialPolynomial, eval_mul, eval_C, eval_map]
  rw [descPochhammer_succ_left]
  simp

private lemma bp_eval_pascal (j : ℕ) (x : ℂ) :
    (binomialPolynomial (j + 1)).eval (x + 1) - (binomialPolynomial (j + 1)).eval x =
      (binomialPolynomial j).eval x := by
  simp only [binomialPolynomial, eval_mul, eval_C, eval_map]
  have hL : (descPochhammer ℤ (j + 1)).eval₂ (Int.castRingHom ℂ) (x + 1) =
      (x + 1) * (descPochhammer ℤ j).eval₂ (Int.castRingHom ℂ) x := by
    rw [descPochhammer_succ_left]
    simp [eval₂_mul, eval₂_X, eval₂_comp]
  have hR : (descPochhammer ℤ (j + 1)).eval₂ (Int.castRingHom ℂ) x =
      (x - (j : ℂ)) * (descPochhammer ℤ j).eval₂ (Int.castRingHom ℂ) x := by
    rw [descPochhammer_succ_right]
    simp [eval₂_mul, eval₂_sub, eval₂_X, eval₂_natCast, mul_comm]
  rw [hL, hR]
  have hfac : ((j + 1).factorial : ℂ) = ((j : ℂ) + 1) * (j.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hne : ((j : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero j)
  rw [hfac]
  field_simp [hne]
  ring

private lemma bp_natDegree_le (j : ℕ) : (binomialPolynomial j).natDegree ≤ j := by
  unfold binomialPolynomial
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_map_le).trans ?_
  rw [descPochhammer_natDegree]

theorem OMA.solution : type_of% @OMA.S_mo_427719.main := by
  intro a _
  let P : ℕ → Polynomial ℂ := fun n => ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j
  refine ⟨P, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · simp [P, entry, binomialPolynomial]
  · intro n hn
    simp only [P, eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [entry, hn.ne']
    · rw [bp_eval_zero (Nat.pos_of_ne_zero hj0), mul_zero]
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [P]
    · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      have hj_le : j ≤ n - 1 := by rw [mem_range] at hj; omega
      exact (bp_natDegree_le j).trans hj_le
  · intro n hn x
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hdiff : (P (n' + 1)).eval (x + 1) - (P (n' + 1)).eval x =
        ∑ j ∈ range n', entry a (j + 1) (n' + 1) * (binomialPolynomial j).eval x := by
      simp only [P, eval_finsetSum, eval_mul, eval_C]
      rw [← sum_sub_distrib]
      rw [Finset.sum_range_succ']
      have h0 : entry a 0 (n' + 1) * (binomialPolynomial 0).eval (x + 1) -
          entry a 0 (n' + 1) * (binomialPolynomial 0).eval x = 0 := by
        simp [binomialPolynomial]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, bp_eval_pascal]
    have hsum : ∑ j ∈ range n', entry a (j + 1) (n' + 1) * (binomialPolynomial j).eval x =
        ∑ k ∈ range (n' + 1), bell a (n' + 1) k * (P k).eval x := by
      simp_rw [entry, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n' := by rw [mem_range] at hk; omega
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [P, eval_finsetSum, eval_mul, eval_C]
      have hsplit : ∑ j ∈ range n', entry a j k * (binomialPolynomial j).eval x =
          (∑ j ∈ range k, entry a j k * (binomialPolynomial j).eval x) +
            ∑ j ∈ Ico k n', entry a j k * (binomialPolynomial j).eval x := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
        exact (Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk_le).symm
      rw [hsplit]
      have hzero : ∑ j ∈ Ico k n', entry a j k * (binomialPolynomial j).eval x = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [entry_eq_zero_of_le a j k (Finset.mem_Ico.mp hj).1, zero_mul]
      rw [hzero, add_zero]
    linear_combination hdiff + hsum
