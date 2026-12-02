import OMAStatements.S_arxiv_2111_11903
import Mathlib

namespace OMA.S_arxiv_2111_11903

private lemma choose_step (m k : ℕ) :
    (m + 1) * (2 * k + m + 2) * (2 * k + m + 3).choose (k + 1) =
    (2 * k + m + 3) * ((m + 2) * (2 * k + m + 2).choose k +
      m * (2 * k + m + 2).choose (k + 1)) := by
  have h1 : (k + 1) * (2 * k + m + 3).choose (k + 1) =
      (2 * k + m + 3) * (2 * k + m + 2).choose k := by
    have := Nat.add_one_mul_choose_eq (2 * k + m + 2) k
    linarith
  have h2 : (k + 1) * (2 * k + m + 2).choose (k + 1) =
      (k + m + 2) * (2 * k + m + 2).choose k := by
    have := Nat.choose_succ_right_eq (2 * k + m + 2) k
    have hsub : 2 * k + m + 2 - k = k + m + 2 := by omega
    rw [hsub] at this
    linarith
  have hmul : (k + 1) * ((m + 1) * (2 * k + m + 2) * (2 * k + m + 3).choose (k + 1)) =
      (k + 1) * ((2 * k + m + 3) * ((m + 2) * (2 * k + m + 2).choose k +
        m * (2 * k + m + 2).choose (k + 1))) := by
    linear_combination (m + 1) * (2 * k + m + 2) * h1 - m * (2 * k + m + 3) * h2
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private lemma catalan_pow_coeff :
    ∀ m k : ℕ,
      (2 * k + m) * PowerSeries.coeff k (PowerSeries.catalanSeries ^ m) =
        m * (2 * k + m).choose k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      intro k
      rcases k with _ | k
      · simp
      · simp [PowerSeries.coeff_one]
    | 1 =>
      intro k
      rw [pow_one, PowerSeries.catalanSeries_coeff]
      have hcat : (k + 1) * catalan k = (2 * k).choose k := by
        rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
        exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom k)
      have hch : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
        have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
          congr 1; omega
        rw [hsym]
        have := Nat.add_one_mul_choose_eq (2 * k) k
        linarith
      have hmul : (k + 1) * ((2 * k + 1) * catalan k) = (k + 1) * (1 * (2 * k + 1).choose k) := by
        linear_combination (2 * k + 1) * hcat - hch
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul
    | m + 2 =>
      intro k
      have hrec : PowerSeries.catalanSeries ^ (m + 2) * PowerSeries.X +
          PowerSeries.catalanSeries ^ m = PowerSeries.catalanSeries ^ (m + 1) := by
        have h := congrArg (fun p => PowerSeries.catalanSeries ^ m * p)
          PowerSeries.catalanSeries_sq_mul_X_add_one
        simp only [mul_add, mul_one] at h
        have h1 : PowerSeries.catalanSeries ^ m * (PowerSeries.catalanSeries ^ 2 * PowerSeries.X) =
            PowerSeries.catalanSeries ^ (m + 2) * PowerSeries.X := by ring
        have h2 : PowerSeries.catalanSeries ^ m * PowerSeries.catalanSeries =
            PowerSeries.catalanSeries ^ (m + 1) := by ring
        rw [h1, h2] at h
        exact h
      have hcoeff := congrArg (PowerSeries.coeff (k + 1)) hrec
      rw [map_add, PowerSeries.coeff_succ_mul_X] at hcoeff
      have ih1 := ih (m + 1) (by omega) (k + 1)
      have ih0 := ih m (by omega) (k + 1)
      have hch := choose_step m k
      have hmul : (2 * k + m + 3) * ((2 * k + (m + 2)) *
          PowerSeries.coeff k (PowerSeries.catalanSeries ^ (m + 2))) =
          (2 * k + m + 3) * ((m + 2) * (2 * k + (m + 2)).choose k) := by
        have ha : 2 * (k + 1) + (m + 1) = 2 * k + m + 3 := by omega
        have hb : 2 * (k + 1) + m = 2 * k + m + 2 := by omega
        have hc : 2 * k + (m + 2) = 2 * k + m + 2 := by omega
        rw [ha] at ih1
        rw [hb] at ih0
        rw [hc]
        zify at hcoeff ih1 ih0 hch ⊢
        linear_combination (2 * k + m + 2) * (2 * k + m + 3) * hcoeff +
          (2 * k + m + 2) * ih1 - (2 * k + m + 3) * ih0 + hch
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k + m + 3) hmul

private theorem w_main : ∀ n l : ℕ, l ≤ n →
    2 * n * PowerSeries.coeff (n - l) (PowerSeries.catalanSeries ^ (2 * l))
      = 2 * l * (2 * n).choose (n - l) := by
  intro n l hln
  have h := catalan_pow_coeff (2 * l) (n - l)
  have heq : 2 * (n - l) + 2 * l = 2 * n := by omega
  rw [heq] at h
  exact h

end OMA.S_arxiv_2111_11903

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903.main := OMA.S_arxiv_2111_11903.w_main
