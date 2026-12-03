import OMAReductions.R_oeis_a257480_R1

open OMA.S_oeis_a257480

def OMA.aux_v2f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, y => if y = 0 then 0 else if y % 2 = 0 then OMA.aux_v2f k (y / 2) + 1 else 0

theorem OMA.aux_v2f_eq : ∀ (k y : ℕ), y ≤ k → OMA.aux_v2f k y = y.factorization 2 := by
  intro k
  induction k with
  | zero =>
    intro y hy
    have : y = 0 := by omega
    rw [this]; simp [OMA.aux_v2f]
  | succ k ih =>
    intro y hy
    show (if y = 0 then 0 else if y % 2 = 0 then OMA.aux_v2f k (y / 2) + 1 else 0) = _
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · rw [if_pos h0, h0]; simp
    · rw [if_neg (by omega)]
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · rw [if_pos h, ih (y / 2) (by omega)]
        have hy2 : y = 2 * (y / 2) := by omega
        have hpos : y / 2 ≠ 0 := by omega
        conv_rhs => rw [hy2]
        rw [Nat.factorization_mul (by norm_num) hpos, Finsupp.add_apply,
          Nat.prime_two.factorization, Finsupp.single_eq_same]
        omega
      · rw [if_neg (by omega)]
        exact (Nat.factorization_eq_zero_of_not_dvd (by omega)).symm

def OMA.aux_Sc (n : ℕ) : ℕ :=
  let x := 4 * n - 3
  let y := 1 + (3 * x + 1) / 2 ^ OMA.aux_v2f 20000 (3 * x + 1)
  (3 + 3 ^ OMA.aux_v2f 20000 y * (y / 2 ^ OMA.aux_v2f 20000 y)) / 6

theorem OMA.aux_Sc_eq (n : ℕ) (hn : n < 1000) : OMA.aux_Sc n = S n := by
  have h1 : 3 * (4 * n - 3) + 1 ≤ 20000 := by omega
  have h2 : 1 + (3 * (4 * n - 3) + 1) / 2 ^ (3 * (4 * n - 3) + 1).factorization 2 ≤ 20000 := by
    have := Nat.div_le_self (3 * (4 * n - 3) + 1) (2 ^ (3 * (4 * n - 3) + 1).factorization 2)
    omega
  unfold OMA.aux_Sc S F
  simp only
  rw [OMA.aux_v2f_eq 20000 _ h1, OMA.aux_v2f_eq 20000 _ h2]

def OMA.aux_reach : ℕ → ℕ → Bool
  | 0, m => m == 1
  | s + 1, m => m == 1 || (decide (m < 1000) && OMA.aux_reach s (OMA.aux_Sc m))

theorem OMA.aux_reach_sound : ∀ (s m : ℕ), OMA.aux_reach s m = true → ∃ t : ℕ, S^[t] m = 1 := by
  intro s
  induction s with
  | zero =>
    intro m h
    have : m = 1 := by simpa [OMA.aux_reach] using h
    exact ⟨0, by simpa using this⟩
  | succ s ih =>
    intro m h
    simp only [OMA.aux_reach, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with h | ⟨hlt, h⟩
    · exact ⟨0, by simpa using h⟩
    · rw [OMA.aux_Sc_eq m hlt] at h
      obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

set_option maxRecDepth 100000 in
theorem OMA.aux_small_reach : ∀ n : ℕ, n ≤ 100 → 1 ≤ n → OMA.aux_reach 25 n = true := by
  decide

theorem OMA.aux_fin : ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ k : ℕ, S^[k] n = 1 :=
  fun n h1 h2 => OMA.aux_reach_sound 25 n (OMA.aux_small_reach n h1 h2)

theorem OMA.solution : OMA.R_oeis_a257480_R1.H1 := OMA.aux_fin
