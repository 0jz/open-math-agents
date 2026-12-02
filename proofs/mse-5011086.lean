import OMAStatements.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  have h4mod : ∀ j : ℕ, 4 ^ j % 3 = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  constructor
  · rintro ⟨k, hk⟩
    have hkeven : k % 2 = 0 := by
      by_contra hodd
      have h2mod : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
        intro m
        rw [pow_succ, pow_mul, show 2 ^ 2 = 4 by norm_num, Nat.mul_mod, h4mod m]
      have h1 := h2mod (k / 2)
      rw [show 2 * (k / 2) + 1 = k by omega, ← hk] at h1
      omega
    refine ⟨k / 2, ?_, ?_⟩
    · by_contra hle
      have hk2 : k ≤ 2 := by omega
      have : 2 ^ k ≤ 4 := by
        interval_cases k <;> norm_num
      omega
    · have hpow : 2 ^ k = 4 ^ (k / 2) := by
        rw [show k = 2 * (k / 2) by omega, pow_mul]
        norm_num
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have hmod := h4mod j
    have hpow : 2 ^ (2 * j) = 4 ^ j := by
      rw [pow_mul]
      norm_num
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
    omega
