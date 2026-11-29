import Mathlib

/-!
# OEIS A072071

Source: https://oeis.org/A072071
Credit: @JensFred

For each n ≥ 0, the term counts integer triples (x,y,z) satisfying
4x^2 + y^2 + 32z^2 = n. The BSD comment in the OEIS entry is a separate
consequence and is not part of this sequence definition.
-/

namespace OMA.S_oeis_a072071

noncomputable def IsA072071 (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ,
    a n = Set.ncard {x : ℤ × ℤ × ℤ | 4 * x.1 ^ 2 + x.2.1 ^ 2 + 32 * x.2.2 ^ 2 = (n : ℤ)}

theorem main : ∃! a : ℕ → ℕ, IsA072071 a := by
  sorry

end OMA.S_oeis_a072071
