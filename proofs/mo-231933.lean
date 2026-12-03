import OMAStatements.S_mo_231933
import Mathlib

open scoped Topology
open Filter OMA.S_mo_231933

private lemma limit_charge : Tendsto charge atTop (𝓝 1) := by
  change Tendsto (fun m : ℕ => 1 - 6 / ((m : ℝ) * (m + 1))) atTop (𝓝 1)
  have hc : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun m : ℕ => (m : ℝ) * (m + 1)) atTop atTop := by
    refine tendsto_atTop_mono ?_ hc
    intro m
    change (m : ℝ) ≤ m * (m + 1)
    nlinarith [sq_nonneg (m : ℝ)]
  have hi := tendsto_inv_atTop_zero.comp hd
  simpa [div_eq_mul_inv, Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (6 : ℝ))).mul hi))

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨by norm_num [charge], ?_, limit_charge⟩
  intro m hm
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) * (m + 1) := by positivity
  simp only [charge, Nat.cast_add, Nat.cast_one]
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr ?_), sub_lt_sub_left ?_ _, sub_lt_self _ (by positivity)⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (m : ℝ) + 3 by positivity)]
  · apply div_lt_div_of_pos_left (by norm_num) hp
    nlinarith
