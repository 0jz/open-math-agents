import OMAReductions.R_oeis_a336744_R1

open OMA.S_oeis_a336744

theorem OMA.aux_ssq_rec (b m : ℕ) (hb : 2 ≤ b) (hm : 0 < m) :
    Ssq b m = (m % b) ^ 2 + Ssq b (m / b) := by
  unfold Ssq
  rw [Nat.digits_def' (by omega) hm]
  simp

theorem OMA.aux_ssq_zero (b : ℕ) : Ssq b 0 = 0 := by
  simp [Ssq]

theorem OMA.aux_ssq_pos (b : ℕ) (hb : 2 ≤ b) : ∀ m : ℕ, 0 < m → 0 < Ssq b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [OMA.aux_ssq_rec b m hb hm]
    rcases Nat.eq_zero_or_pos (m % b) with h0 | h0
    · have hd : b ∣ m := Nat.dvd_of_mod_eq_zero h0
      have hq : 0 < m / b := Nat.div_pos (Nat.le_of_dvd hm hd) (by omega)
      have := ih (m / b) (Nat.div_lt_self hm (by omega)) hq
      omega
    · have : 0 < (m % b) ^ 2 := pow_pos h0 2
      omega

theorem OMA.aux_two_le (m : ℕ) : Ssq 2 m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · rw [h0, OMA.aux_ssq_zero]
    · rw [OMA.aux_ssq_rec 2 m le_rfl hm]
      have h1 := ih (m / 2) (Nat.div_lt_self hm (by omega))
      have h2 : m % 2 < 2 := Nat.mod_lt m (by omega)
      have h3 : (m % 2) ^ 2 = m % 2 := by
        interval_cases (m % 2) <;> simp
      omega

theorem OMA.aux_two_lt (m : ℕ) (hm : 2 ≤ m) : Ssq 2 m < m := by
  rw [OMA.aux_ssq_rec 2 m le_rfl (by omega)]
  have h1 := OMA.aux_two_le (m / 2)
  have h2 : m % 2 < 2 := Nat.mod_lt m (by omega)
  have h3 : (m % 2) ^ 2 = m % 2 := by
    interval_cases (m % 2) <;> simp
  omega

theorem OMA.aux_two_reach : ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, (Ssq 2)^[t] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with h | h
    · exact ⟨0, by simp; omega⟩
    · obtain ⟨t, ht⟩ := ih (Ssq 2 m) (OMA.aux_two_lt m h) (OMA.aux_ssq_pos 2 le_rfl m (by omega))
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem OMA.aux_four_small (q : ℕ) (hq : q < 4) : Ssq 4 q = q ^ 2 := by
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · rw [h0, OMA.aux_ssq_zero]; rfl
  · rw [OMA.aux_ssq_rec 4 q (by omega) h0, Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq, OMA.aux_ssq_zero]
    rfl

theorem OMA.aux_four_le (m : ℕ) : Ssq 4 m ≤ m + 6 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · rw [h0, OMA.aux_ssq_zero]; omega
    · rw [OMA.aux_ssq_rec 4 m (by omega) hm]
      have hd : m % 4 < 4 := Nat.mod_lt m (by omega)
      have hsq : (m % 4) ^ 2 ≤ m % 4 + 6 := by
        interval_cases (m % 4) <;> simp
      rcases Nat.lt_or_ge (m / 4) 4 with hq | hq
      · rw [OMA.aux_four_small (m / 4) hq]
        have hq2 : (m / 4) ^ 2 ≤ 3 * (m / 4) := by
          interval_cases (m / 4) <;> simp
        omega
      · have h1 := ih (m / 4) (Nat.div_lt_self hm (by omega))
        have hsq9 : (m % 4) ^ 2 ≤ 9 := by
          interval_cases (m % 4) <;> simp
        omega

theorem OMA.aux_four_lt (m : ℕ) (hm : 30 ≤ m) : Ssq 4 m < m := by
  rw [OMA.aux_ssq_rec 4 m (by omega) (by omega)]
  have h1 := OMA.aux_four_le (m / 4)
  have hd : m % 4 < 4 := Nat.mod_lt m (by omega)
  have hsq9 : (m % 4) ^ 2 ≤ 9 := by
    interval_cases (m % 4) <;> simp
  omega

def OMA.aux_g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => if m = 0 then 0 else (m % 4) ^ 2 + OMA.aux_g k (m / 4)

theorem OMA.aux_g_eq : ∀ (k m : ℕ), m ≤ k → OMA.aux_g k m = Ssq 4 m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    rw [this, OMA.aux_ssq_zero]; rfl
  | succ k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, OMA.aux_ssq_zero]; rfl
    · rw [OMA.aux_ssq_rec 4 m (by omega) h0]
      show (if m = 0 then 0 else (m % 4) ^ 2 + OMA.aux_g k (m / 4)) = _
      rw [if_neg (by omega), ih (m / 4) (by omega)]

def OMA.aux_reach : ℕ → ℕ → Bool
  | 0, m => m == 1
  | s + 1, m => m == 1 || (decide (m < 40) && OMA.aux_reach s (OMA.aux_g 40 m))

theorem OMA.aux_reach_sound : ∀ (s m : ℕ), OMA.aux_reach s m = true → ∃ t : ℕ, (Ssq 4)^[t] m = 1 := by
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
    · rw [OMA.aux_g_eq 40 m (by omega)] at h
      obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem OMA.aux_four_small_reach : ∀ m : ℕ, m < 30 → 1 ≤ m → OMA.aux_reach 10 m = true := by
  decide

theorem OMA.aux_four_reach : ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, (Ssq 4)^[t] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 30 with h | h
    · exact OMA.aux_reach_sound 10 m (OMA.aux_four_small_reach m h hm)
    · obtain ⟨t, ht⟩ := ih (Ssq 4 m) (OMA.aux_four_lt m h) (OMA.aux_ssq_pos 4 (by omega) m (by omega))
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem OMA.aux_happy : ∀ b : ℕ, b = 2 ∨ b = 4 → Ssq b 1 = 1 ∧
    ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, (Ssq b)^[t] m = 1 := by
  intro b hb
  rcases hb with rfl | rfl
  · exact ⟨by rw [OMA.aux_ssq_rec 2 1 le_rfl (by omega)]; simp [OMA.aux_ssq_zero], OMA.aux_two_reach⟩
  · exact ⟨by rw [OMA.aux_ssq_rec 4 1 (by omega) (by omega)]; simp [OMA.aux_ssq_zero], OMA.aux_four_reach⟩

theorem OMA.solution : OMA.R_oeis_a336744_R1.H1 := OMA.aux_happy
