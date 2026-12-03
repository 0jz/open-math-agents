import OMAStatements.S_arxiv_2510_09588
import Mathlib

open OMA.S_arxiv_2510_09588

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_09588.main := by
  have hinv_m : ∀ m : ℕ, inv (m + 2) = (3 ^ (m + 2), 3 ^ m + 2) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      show tripleCover 2 0 (inv (m + 2)) = (3 ^ (m + 1 + 2), 3 ^ (m + 1) + 2)
      rw [ih, tripleCover]
      ext <;> dsimp only <;> ring
  have hpart1 : ∀ n : ℕ, 1 < n →
      (inv n).1 = 3 ^ n ∧ (inv n).2 = 3 ^ (n - 2) + 2 ∧
      (invS n).1 = 3 ^ (n + 1) ∧ (invS n).2 = 3 ^ (n - 1) ∧
      (inv n).1 = 9 * (inv n).2 - 18 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    rw [hinv_m m]
    simp only [invS, tripleCover, hinv_m m, Nat.add_sub_cancel,
               show m + 2 - 1 = m + 1 by omega]
    refine ⟨trivial, trivial, by ring, by ring, by ring⟩
  refine ⟨hpart1, ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => (9 : ℝ) / (1 + 2 * ((1 / 3 : ℝ) ^ (n - 2))))
      Filter.atTop (nhds (9 / (1 + 2 * 0))) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ (n - 2)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun m : ℕ => (1 / 3 : ℝ) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact h0.comp (Filter.tendsto_sub_atTop_nat 2)
    exact tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)) (by norm_num)
  rw [mul_zero, add_zero, div_one] at hlim
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨2, fun n hn => ?_⟩
  obtain ⟨h1, h2, -, -, -⟩ := hpart1 n (by omega)
  rw [h1, h2]
  push_cast
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n - 2) := by positivity
  have hpow : (3 : ℝ) ^ n = 9 * (3 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega]
    rw [pow_add]; ring
  rw [hpow, one_div, inv_pow]
  have hden : (3 : ℝ) ^ (n - 2) + 2 ≠ 0 := by positivity
  field_simp [h3pos.ne', hden]
