import OMAReductions.R_wpc_omv_conjecture_R1

open Filter

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro h ε hε ⟨alg, T, C, hC, hT, hs⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  set δ : ℝ := ε - 1 / ((k : ℝ) + 1) with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop C)
  refine h k ⟨alg, T, max N₁ 1, fun n hn => ?_, hs⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hCn : C ≤ (n : ℝ) ^ δ := hN₁ n (le_trans (le_max_left _ _) hn)
  calc (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hT n (by omega)
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (3 - ε) :=
        mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hnpos.le _)
    _ = (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) := by
        rw [← Real.rpow_add hnpos]; congr 1; rw [hδ]; ring
