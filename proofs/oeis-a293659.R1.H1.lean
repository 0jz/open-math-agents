import OMAReductions.R_oeis_a293659_R1

-- Step oeis-a293659.R1.H1: hypothesis H1 of reduction oeis-a293659.R1
-- 211 = [1,5,5] in base 6; its rotations are 211, 71 and 191, all prime, and the digits are not all equal.

open OMA.S_oeis_a293659 in
theorem OMA.solution : OMA.R_oeis_a293659_R1.H1 := by
  show 211 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n}
  have hd : Nat.digits 6 211 = [1, 5, 5] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    rw [hd, ← List.rotate_mod]
    have : k % [1, 5, 5].length < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : k % [1, 5, 5].length <;> norm_num [Nat.ofDigits]
  · intro h
    unfold HasEqualDigits at h; rw [hd] at h
    have := h 1 (by simp) 5 (by simp)
    omega
