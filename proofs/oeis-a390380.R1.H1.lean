import OMAReductions.R_oeis_a390380_R1

-- Step oeis-a390380.R1.H1: hypothesis H1 of reduction oeis-a390380.R1
-- All of |x|, |y|, |z| are below 82; for each pair (|x|, |y|) the kernel checks that
-- |x|^2 + |y|^2 - 6563 is not a perfect square.

open OMA.S_oeis_a390380 in
theorem OMA.solution : OMA.R_oeis_a390380_R1.H1 := by
  show (6563 : ℤ) ∈ exceptions
  have key : ∀ a : ℕ, a < 82 → ∀ b : ℕ, b < 82 →
      a ^ 2 + b ^ 2 < 6563 ∨ Nat.sqrt (a ^ 2 + b ^ 2 - 6563) ^ 2 ≠ a ^ 2 + b ^ 2 - 6563 := by
    decide +kernel
  rintro ⟨x, y, z, hx, hy, hz, h⟩
  have bnd : ∀ t : ℤ, t ^ 2 ≤ 6563 → t.natAbs < 82 := by
    intro t ht
    have h1 : ((t.natAbs : ℤ)) ^ 2 ≤ 6563 := by rw [Int.natAbs_sq]; exact ht
    have h2 : t.natAbs ^ 2 ≤ 6563 := by exact_mod_cast h1
    nlinarith
  have hx' : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq x
  have hy' : ((y.natAbs ^ 2 : ℕ) : ℤ) = y ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq y
  have hz' : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq z
  have e : x.natAbs ^ 2 + y.natAbs ^ 2 = 6563 + z.natAbs ^ 2 := by
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = ((6563 + z.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, hx', hy', hz']; push_cast; linarith
    exact_mod_cast this
  rcases key _ (bnd x hx) _ (bnd y hy) with h1 | h1
  · omega
  · apply h1
    rw [e, Nat.add_sub_cancel_left, Nat.sqrt_eq']
