import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1
import Mathlib

open Filter

/-- An Ulam sequence is monotone. -/
theorem OMA.ulam_mono {a : ℕ → ℕ} (h : Erdos342.IsUlamSequence a) : Monotone a := by
  obtain ⟨h0, h1, hs⟩ := h
  refine monotone_nat_of_le_succ fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · show a 0 ≤ a 1
    rw [h0, h1]
    norm_num
  · have h2 := (hs (n + 1) (by omega)).1
    rw [Nat.add_sub_cancel] at h2
    exact h2.le

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  intro h a ha M
  obtain ⟨K, hK⟩ := h a ha (2 * M)
  rw [eventually_atTop]
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by
    have hpos : 0 < 2 ^ K := by positivity
    omega
  have hk : K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1 := hK (Nat.log 2 n) hk
  have h2 := OMA.ulam_mono ha hle
  have hpow : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := by ring
  rw [hpow] at hlt
  have h3 : M * n ≤ M * (2 * 2 ^ Nat.log 2 n) := Nat.mul_le_mul_left M hlt.le
  linarith
