import OMAReductions.R_oeis_a253647_R1
import Mathlib

-- Step oeis-a253647.R1.H1: n^4 mod 10000 only depends on n mod 10000; check the residues 100a + b.

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a253647_R1.H1 := by
  have key : ∀ a < 100, ∀ b < 100, 5 ∣ (100 * a + b) →
      (100 * a + b) ^ 4 % 10000 = 0 ∨ (100 * a + b) ^ 4 % 10000 = 625 := by
    decide +kernel
  intro n hn
  rw [Nat.pow_mod]
  have e : n % 10000 = 100 * (n % 10000 / 100) + n % 10000 % 100 := by omega
  rw [e]
  exact key _ (by omega) _ (by omega) (by omega)
