import OMAReductions.R_oeis_a000079_R1_H2_R1

-- Credit: @asher-lanzone

open OMA.S_oeis_a000079

private def descends (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ 8192 ∧ b < r)
  | k + 1, a, b =>
    if a ≤ 8192 ∧ b < r then true
    else if a % 2 ≠ 0 then false
    else if b % 2 = 0 then descends r k (a / 2) (b / 2)
    else descends r k (3 * a) (3 * b + 1)

private theorem descends_sound (r q k a b : ℕ) (h : descends r k a b = true) :
    ∃ j : ℕ, hailstoneStep^[j] (a * q + b) < 8192 * q + r := by
  have done (a b : ℕ) (le : a ≤ 8192 ∧ b < r) :
      ∃ j : ℕ, hailstoneStep^[j] (a * q + b) < 8192 * q + r :=
    ⟨0, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q le.1) le.2⟩
  induction k generalizing a b with
  | zero => exact done a b (of_decide_eq_true h)
  | succ k ih =>
    by_cases hd : a ≤ 8192 ∧ b < r
    · exact done a b hd
    by_cases ha : a % 2 = 0
    · have parity : (a * q + b) % 2 = b % 2 := by simp [Nat.add_mod, Nat.mul_mod, ha]
      by_cases hb : b % 2 = 0
      · have next : hailstoneStep (a * q + b) = a / 2 * q + b / 2 := by
          simp only [hailstoneStep, parity, hb, if_true]
          have ea : a = 2 * (a / 2) := by omega
          have eb : b = 2 * (b / 2) := by omega
          conv_lhs => rw [ea, eb, Nat.mul_assoc, ← Nat.mul_add]
          simp
        obtain ⟨j, hj⟩ := ih (a / 2) (b / 2) (by simpa [descends, hd, ha, hb] using h)
        exact ⟨j + 1, by simpa only [Function.iterate_succ_apply, next] using hj⟩
      · have next : hailstoneStep (a * q + b) = 3 * a * q + (3 * b + 1) := by
          simp only [hailstoneStep, parity, hb, if_false]
          ring
        obtain ⟨j, hj⟩ := ih (3 * a) (3 * b + 1) (by simpa [descends, hd, ha, hb] using h)
        exact ⟨j + 1, by simpa only [Function.iterate_succ_apply, next] using hj⟩
    · simp [descends, hd, ha] at h

theorem OMA.solution : OMA.R_oeis_a000079_R1_H2_R1.H1 := by
  intro n _ _ hr
  let residues : List ℕ :=
    [231, 423, 583, 615, 679, 935, 999, 1191, 1447, 1607, 1703, 2023,
     2471, 2631, 2663, 3047, 3143, 3495, 3559, 3655, 3687,
     3911, 4071, 4199, 4327, 4455, 4519, 4679, 4711, 5031, 5095, 5191,
     5543, 5607, 5703, 5799, 5959, 6119, 6215, 6375, 6567, 6631, 6727,
     6983, 7079, 7143, 7239, 7399, 7495, 7591, 7655, 7751, 7847, 7911,
     8007, 8103, 8167]
  have table : residues.all (fun r => descends r 21 8192 r) = true := by decide
  have cert := List.all_eq_true.mp table (n % 8192) hr
  simpa only [Nat.div_add_mod] using
    descends_sound (n % 8192) (n / 8192) 21 8192 (n % 8192) cert
