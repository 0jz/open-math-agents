import OMAStatements.S_arxiv_2003_10911

open Finset

private lemma exp_neg_two_mul_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hsum : ∑ i ∈ range 3, (2 * t) ^ i / (i.factorial : ℝ) ≤ Real.exp (2 * t) :=
    Real.sum_le_exp_of_nonneg (by linarith) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hpoly : 1 ≤ (1 + 2 * t + (2 * t) ^ 2 / 2) * (1 - t) := by nlinarith
  have hprod : 1 ≤ Real.exp (2 * t) * (1 - t) :=
    hpoly.trans (mul_le_mul_of_nonneg_right hsum (by linarith))
  have hpos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hprod hpos.le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul
  simpa using hmul

private lemma descFactorial_eq_prod (n q : ℕ) (hq : q ≤ n) :
    (n.descFactorial q : ℝ) = ∏ i ∈ range q, ((n : ℝ) - (i : ℝ)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (Nat.le_of_succ_le hq)]
    rw [Nat.cast_sub (Nat.lt_of_succ_le hq).le]
    ring

private lemma descFactorial_le_pow_real (n q : ℕ) :
    (n.descFactorial q : ℝ) ≤ (n : ℝ) ^ q := by
  have hnat : n.descFactorial q ≤ n ^ q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.descFactorial_succ, pow_succ]
      calc (n - q) * n.descFactorial q
          ≤ n * n.descFactorial q := Nat.mul_le_mul_right _ (Nat.sub_le n q)
        _ ≤ n * n ^ q := Nat.mul_le_mul_left _ ih
        _ = n ^ q * n := Nat.mul_comm _ _
  exact_mod_cast hnat

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10911.main := by
  intro n q hqn
  refine ⟨?_, ?_, descFactorial_le_pow_real n q⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.add_one_le_exp (-((q : ℝ) ^ 2 / (n : ℝ)))]
  · by_cases hq0 : q = 0
    · subst hq0; simp
    · have hn0 : 0 < (n : ℝ) := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      have hqle : q ≤ n := by omega
      rw [descFactorial_eq_prod n q hqle]
      have hprod_eq : ∏ i ∈ range q, ((n : ℝ) - (i : ℝ)) =
          (n : ℝ) ^ q * ∏ i ∈ range q, (1 - (i : ℝ) / (n : ℝ)) := by
        have hpow : (n : ℝ) ^ q = ∏ _i ∈ range q, (n : ℝ) := by simp
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        field_simp [hn0.ne']
      rw [hprod_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hterm : ∀ i ∈ range q, Real.exp (-2 * ((i : ℝ) / (n : ℝ))) ≤ 1 - (i : ℝ) / (n : ℝ) := by
        intro i hi
        rw [Finset.mem_range] at hi
        refine exp_neg_two_mul_le ((i : ℝ) / (n : ℝ)) (by positivity) ?_
        rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
        have : 2 * i ≤ n := by omega
        have hcast : (2 : ℝ) * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hprod_exp : ∏ i ∈ range q, Real.exp (-2 * ((i : ℝ) / (n : ℝ))) ≤
          ∏ i ∈ range q, (1 - (i : ℝ) / (n : ℝ)) :=
        Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) hterm
      rw [← Real.exp_sum] at hprod_exp
      refine le_trans (Real.exp_le_exp.mpr ?_) hprod_exp
      have hsum_nat_all : ∀ k : ℕ, 2 * ∑ i ∈ range k, i = k * (k - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          cases m with
          | zero => simp
          | succ r =>
            simp only [Nat.add_sub_cancel]
            ring
      have hsum_nat : 2 * ∑ i ∈ range q, i = q * (q - 1) := hsum_nat_all q
      have hsum_real : (2 : ℝ) * ∑ i ∈ range q, (i : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
        have h1 : ((2 * ∑ i ∈ range q, i : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := by
          exact_mod_cast hsum_nat
        push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq0)] at h1
        exact h1
      have hsum_eq : ∑ i ∈ range q, (-2 * ((i : ℝ) / (n : ℝ))) =
          -(((q : ℝ) * ((q : ℝ) - 1)) / (n : ℝ)) := by
        have hfactor : ∑ i ∈ range q, (-2 * ((i : ℝ) / (n : ℝ))) =
            -(((2 : ℝ) * ∑ i ∈ range q, (i : ℝ)) / (n : ℝ)) := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hfactor, hsum_real]
      rw [hsum_eq]
      have hnum : (q : ℝ) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ 2 := by
        have hqpos : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum hn0.le
      linarith
