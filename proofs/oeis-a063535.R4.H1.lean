import OMAReductions.R_oeis_a063535_R4

theorem OMA.solution : OMA.R_oeis_a063535_R4.H1 := by
  rintro q ⟨k, rfl, h⟩
  refine ⟨k, rfl, ?_⟩
  have h' : ((Nat.nth Nat.Prime (k + 1) : ℕ) : ℤ) ^ 2 <
      (Nat.nth Nat.Prime k : ℤ) * (Nat.nth Nat.Prime (k + 2) : ℤ) := by exact_mod_cast h
  nlinarith [sq_nonneg ((Nat.nth Nat.Prime (k + 2) : ℤ) - (Nat.nth Nat.Prime k : ℤ)),
    sq_nonneg ((Nat.nth Nat.Prime (k + 2) : ℤ) + (Nat.nth Nat.Prime k : ℤ) - 2 * (Nat.nth Nat.Prime (k + 1) : ℤ)),
    (Nat.cast_nonneg (Nat.nth Nat.Prime (k + 1)) : (0 : ℤ) ≤ _)]
