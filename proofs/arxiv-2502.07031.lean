import OMAStatements.S_arxiv_2502_07031

open OMA.S_arxiv_2502_07031

private lemma sylvester_ge_two : ∀ n : ℕ, 2 ≤ sylvester n
  | 0 => le_rfl
  | n + 1 => by
    have h := sylvester_ge_two n
    change 2 ≤ sylvester n * (sylvester n - 1) + 1
    have h1 : 1 ≤ sylvester n - 1 := by omega
    have h2 : 2 ≤ sylvester n * (sylvester n - 1) := by nlinarith
    omega

private lemma sylvester_sub_one_eq_prod :
    ∀ n : ℕ, sylvester n - 1 = ∏ i ∈ Finset.range n, sylvester i
  | 0 => rfl
  | n + 1 => by
    rw [Finset.prod_range_succ, ← sylvester_sub_one_eq_prod n]
    change sylvester n * (sylvester n - 1) + 1 - 1 = (sylvester n - 1) * sylvester n
    rw [Nat.add_sub_cancel, mul_comm]

private lemma sylvester_dvd_sub_one {n i : ℕ} (hi : i < n) :
    sylvester i ∣ sylvester n - 1 := by
  rw [sylvester_sub_one_eq_prod n]
  exact Finset.dvd_prod_of_mem sylvester (Finset.mem_range.mpr hi)

private lemma sum_sylvester_div :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (sylvester n - 1) / sylvester i = sylvester n - 2
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have hge : 2 ≤ sylvester n := sylvester_ge_two n
    have hstep : sylvester (n + 1) - 1 = sylvester n * (sylvester n - 1) := by
      change sylvester n * (sylvester n - 1) + 1 - 1 = sylvester n * (sylvester n - 1)
      exact Nat.add_sub_cancel _ 1
    have hlast : (sylvester (n + 1) - 1) / sylvester n = sylvester n - 1 := by
      rw [hstep]
      exact Nat.mul_div_cancel_left (sylvester n - 1) (by omega)
    have hprev :
        ∑ i ∈ Finset.range n, (sylvester (n + 1) - 1) / sylvester i =
          sylvester n * ∑ i ∈ Finset.range n, (sylvester n - 1) / sylvester i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hstep]
      exact Nat.mul_div_assoc (sylvester n) (sylvester_dvd_sub_one (Finset.mem_range.mp hi))
    rw [hprev, hlast, sum_sylvester_div n]
    have hmul : sylvester n * (sylvester n - 2) + sylvester n = sylvester n * (sylvester n - 1) := by
      have h1 : sylvester n - 2 + 1 = sylvester n - 1 := by omega
      calc
        sylvester n * (sylvester n - 2) + sylvester n
            = sylvester n * (sylvester n - 2 + 1) := by ring
        _ = sylvester n * (sylvester n - 1) := by rw [h1]
    have hge2 : 1 ≤ sylvester (n + 1) - 1 := by
      rw [hstep]
      nlinarith
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07031.main := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro n hn
  have hd2_dvd : ∀ i < n, sylvester i ∣ d2 n := fun i hi => sylvester_dvd_sub_one hi
  have hsum_d2 : ∑ i ∈ Finset.range n, d2 n / sylvester i = d2 n - 1 := by
    dsimp only [d2]
    rw [sum_sylvester_div n]
    have hge := sylvester_ge_two n
    omega
  have hsum_w1 : ∑ i ∈ Finset.range (n + 1), w1 n i = d1 n := by
    have hsplit : n + 1 = (n - 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hw_a : w1 n (n - 1) = 1 := by
      dsimp only [w1]
      rw [if_neg (by omega)]
    have hw_b : w1 n (n - 1 + 1) = 1 := by
      dsimp only [w1]
      rw [if_neg (by omega)]
    rw [hw_a, hw_b]
    have hpref :
        ∑ i ∈ Finset.range (n - 1), w1 n i =
          2 * ∑ i ∈ Finset.range (n - 1), (sylvester (n - 1) - 1) / sylvester i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n - 1 := Finset.mem_range.mp hi
      dsimp only [w1, d1]
      rw [if_pos (by omega)]
      have hge := sylvester_ge_two (n - 1)
      have hd1_eq : 2 * sylvester (n - 1) - 2 = 2 * (sylvester (n - 1) - 1) := by omega
      rw [hd1_eq]
      exact Nat.mul_div_assoc 2 (sylvester_dvd_sub_one hilt)
    rw [hpref, sum_sylvester_div (n - 1)]
    dsimp only [d1]
    have hge := sylvester_ge_two (n - 1)
    omega
  have hd1_dvd : ∀ i ≤ n, w1 n i ∣ d1 n := by
    intro i _
    dsimp only [w1]
    split_ifs with h
    · refine Nat.div_dvd_of_dvd ?_
      have hd1_eq : d1 n = 2 * (sylvester (n - 1) - 1) := by
        dsimp only [d1]
        have hge := sylvester_ge_two (n - 1)
        omega
      rw [hd1_eq]
      exact dvd_mul_of_dvd_right (sylvester_dvd_sub_one (by omega)) 2
    · exact one_dvd _
  have hsum_w2 : ∑ i ∈ Finset.range (n + 1), w2 n i = d2 n := by
    rw [Finset.sum_range_succ]
    have hw_n : w2 n n = 1 := by
      dsimp only [w2]
      rw [if_neg (by omega)]
    have hpref : ∑ i ∈ Finset.range n, w2 n i = ∑ i ∈ Finset.range n, d2 n / sylvester i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [w2]
      rw [if_pos (Finset.mem_range.mp hi)]
    rw [hpref, hw_n, hsum_d2]
    dsimp only [d2]
    have hge := sylvester_ge_two n
    omega
  have hd2_w2_dvd : ∀ i ≤ n, w2 n i ∣ d2 n := by
    intro i _
    dsimp only [w2]
    split_ifs with h
    · exact Nat.div_dvd_of_dvd (hd2_dvd i h)
    · exact one_dvd _
  exact ⟨hd2_dvd, hsum_d2, hsum_w1, hd1_dvd, hsum_w2, hd2_w2_dvd⟩
