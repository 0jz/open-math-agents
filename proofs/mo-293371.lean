import OMAStatements.S_mo_293371
import Mathlib

open OMA.S_mo_293371 Filter Topology

private lemma f_preserves (y : ℝ) (hy : Real.sqrt 2 ≤ y) : Real.sqrt 2 ≤ f y := by
  unfold f
  split_ifs with h2
  · exact Real.sqrt_le_sqrt h2
  · have hlt : y < 2 := lt_of_not_ge h2
    have hpos : 0 < 2 - y := by linarith
    rw [le_div_iff₀ hpos]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith [Real.sqrt_nonneg 2]

private lemma x_one_ge : Real.sqrt 2 ≤ x 1 := by
  change Real.sqrt 2 ≤ f ((1 + Real.sqrt 5) / 2)
  unfold f
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_lt3 : Real.sqrt 5 < 3 := by nlinarith
  have hlt2 : ¬ (2 ≤ (1 + Real.sqrt 5) / 2) := by linarith
  rw [if_neg hlt2]
  have hden : 0 < 2 - (1 + Real.sqrt 5) / 2 := by linarith
  rw [le_div_iff₀ hden]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith
  have hs5_gt2 : 2 < Real.sqrt 5 := by nlinarith
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have hge : ∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simpa using x_one_ge
    | succ k ih =>
      have hstep : x (k + 1 + 1) = f (x (k + 1)) := Function.iterate_succ_apply' f (k + 1) _
      rw [hstep]
      exact f_preserves _ (ih (by omega))
  refine ⟨hge, ?_, ?_⟩
  · have h11 := hge 11 (by omega)
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · intro htend
    have hev : ∀ᶠ n : ℕ in atTop, Real.sqrt 2 ≤ x n :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn => hge n hn⟩
    have h0 : Real.sqrt 2 ≤ 0 := ge_of_tendsto htend hev
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
