import OMAStatements.S_mo_239351
import Mathlib

private lemma mo_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    q ^ ((n + 1)^2) ≤ q ^ (n + 1) := by
  apply pow_le_pow_of_le_one hq0 hq1.le
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq0 hq1
  have h : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hg := (hasSum_geometric_of_norm_lt_one h).mul_right q
  have hs : HasSum (fun n : ℕ => q ^ (n+1)) (q / (1-q)) := by
    simpa [pow_succ, div_eq_mul_inv, mul_comm] using hg
  have ht := Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) (mo_bound q hq0 hq1) hs.summable
  exact ⟨ht, hs.tsum_eq ▸ ht.tsum_le_tsum (mo_bound q hq0 hq1) hs.summable⟩
