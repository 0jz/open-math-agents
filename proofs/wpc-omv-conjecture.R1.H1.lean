import OMAReductions.R_wpc_omv_conjecture_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro h ε hε hex
  obtain ⟨alg, T, C, hC, hT, hsolve⟩ := hex
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 / (k + 1 : ℝ) < ε := by
    have hkpos : 0 < (k : ℝ) + 1 := by positivity
    have hmul := (div_lt_iff₀ hε).mp hk
    apply (div_lt_iff₀ hkpos).2
    nlinarith
  let δ : ℝ := ε - 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := sub_pos.mpr hk1
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp ht C
  refine h k ⟨alg, T, max 1 N, ?_, hsolve⟩
  intro n hn
  have hnp : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  have hnpr : 0 < (n : ℝ) := by exact_mod_cast hnp
  calc
    (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hT n hnp
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (3 - ε) :=
      mul_le_mul_of_nonneg_right (hN n ((le_max_right _ _).trans hn)) (Real.rpow_nonneg hnpr.le _)
    _ = (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) := by
      rw [← Real.rpow_add hnpr]
      congr 1
      dsimp [δ]
      ring
