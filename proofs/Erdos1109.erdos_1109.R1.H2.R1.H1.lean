import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1
import Mathlib

/-- From `x ^ m ≤ C * N` with `ε * m ≥ 1`, `C ≥ 1`, `N ≥ 1` one gets `x ≤ C * N ^ ε`. -/
theorem OMA.root_bound (x ε : ℝ) (m C N : ℕ) (hx : 0 ≤ x) (hm : 1 ≤ ε * m) (hm0 : m ≠ 0)
    (hC : 1 ≤ C) (hN : 1 ≤ N) (h : x ^ m ≤ (C : ℝ) * N) : x ≤ C * (N : ℝ) ^ ε := by
  by_contra hcon
  push_neg at hcon
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 0 < (N : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hpos : 0 ≤ (C : ℝ) * (N : ℝ) ^ ε := by positivity
  have h1 : ((C : ℝ) * (N : ℝ) ^ ε) ^ m < x ^ m := pow_lt_pow_left₀ hcon hpos hm0
  have h2 : ((C : ℝ) * (N : ℝ) ^ ε) ^ m = (C : ℝ) ^ m * (N : ℝ) ^ (ε * m) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε) m, ← Real.rpow_mul (by linarith)]
  have h3 : (C : ℝ) ≤ (C : ℝ) ^ m := le_self_pow₀ hC' hm0
  have h4 : (N : ℝ) ≤ (N : ℝ) ^ (ε * m) := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ (ε * m) := Real.rpow_le_rpow_of_exponent_le hN' hm
  have h5 : (C : ℝ) * N ≤ (C : ℝ) ^ m * (N : ℝ) ^ (ε * m) :=
    mul_le_mul h3 h4 (by linarith) (by positivity)
  rw [h2] at h1
  linarith

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H1 := by
  intro h ε hε _
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  have hm2 : 2 ≤ max 2 m0 := le_max_left _ _
  have hmm0 : (m0 : ℝ) ≤ ((max 2 m0 : ℕ) : ℝ) := by exact_mod_cast le_max_right 2 m0
  have hεm : 1 ≤ ε * ((max 2 m0 : ℕ) : ℝ) := by
    have h1 := (div_lt_iff₀ hε).mp hm0
    have h2 := mul_le_mul_of_nonneg_left hmm0 hε.le
    linarith
  obtain ⟨C, N₀, hC, hb⟩ := h (max 2 m0) hm2
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hfb := hb N hN0
  have hfb' : ((Erdos1109.f N : ℝ)) ^ (max 2 m0) ≤ (C : ℝ) * N := by exact_mod_cast hfb
  have key := OMA.root_bound (Erdos1109.f N : ℝ) ε (max 2 m0) C N (Nat.cast_nonneg _) hεm
    (by omega) hC hN1 hfb'
  show ‖(Erdos1109.f N : ℝ)‖ ≤ (C : ℝ) * ‖(N : ℝ) ^ ε‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact key
