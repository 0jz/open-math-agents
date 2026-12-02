import OMAStatements.S_mo_148548
import Mathlib
open FormalMultilinearSeries OMA.S_mo_148548
open scoped NNReal ENNReal

private lemma rad (d : ℕ) (scale : ℝ) (a : ℕ → ℂ) (hr : 1 ≤ (ofScalars ℂ a).radius) : 1 ≤ (ofScalars ℂ (lagged d scale a)).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hl
  let s := NNReal.sqrt r
  have he : (s : ℝ)^2 = (r : ℝ) := by exact_mod_cast NNReal.sq_sqrt r
  have hrl : r < 1 := by exact_mod_cast hl
  have hrR : (r : ℝ) < 1 := by exact_mod_cast hrl
  have hs : (s : ℝ) < 1 := by nlinarith [sq_nonneg ((s : ℝ)-1)]
  have hs' : (s : ℝ≥0∞) < 1 := by exact_mod_cast (show s < 1 by exact_mod_cast hs)
  obtain ⟨C,hC,h⟩ := (ofScalars ℂ a).norm_mul_pow_le_of_lt_radius (hs'.trans_le hr)
  simp only [ofScalars_norm] at h
  apply le_radius_of_bound _ (‖(scale : ℂ)^d‖ * (C*C))
  intro n
  rw [ofScalars_norm, lagged]
  split_ifs with hn
  · have hp : (s : ℝ)^n ≤ (s : ℝ)^(n-d) := pow_le_pow_of_le_one (by positivity) hs.le (Nat.sub_le ..)
    rw [norm_mul, norm_mul, norm_star, ← he, pow_right_comm, pow_two]
    calc
      _ = ‖(scale : ℂ)^d‖ * ((‖a n‖ * (s : ℝ)^n) * (‖a (n-d)‖ * (s : ℝ)^n)) := by ring
      _ ≤ _ := by gcongr; exacts [h n, (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (h _)]
  · simp only [norm_zero, zero_mul]; positivity

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a _ _ _ hr
  have H := rad d scale a hr
  exact ⟨H, FormalMultilinearSeries.analyticOnNhd.mono (Metric.eball_subset_eball H)⟩
