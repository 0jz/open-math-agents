import Mathlib

/-!
# Asymptotics of infinite Gauss sums

Source: https://mathoverflow.net/questions/16303
Credit: @bufoproover

Describe the error term as `T → ∞` in the asymptotics of
`S(T,a) = ∑_{k ∈ ℤⁿ} exp(-(|k|² + |k+a|²) / (2T))`, uniformly in the
integer shift `a ∈ ℤⁿ`. The source is particularly interested in shifts
with `|a| = O(T^(1-ε))` for some small positive `ε`.

The dimension `n` is a natural number, and `T` tends to infinity through
positive real values. Lattice vectors are indexed by `Fin n`, addition is
coordinatewise, and `|x|²` is the sum of the squares of the coordinates.
The infinite sum is taken over the entire lattice using `tsum`.

The error term is stated after dividing by the leading factor
`(πT)^(n/2) exp(-|a|²/(4T))`, with a real exponent `n/2`. If `r` is the
number of coordinates of `a` congruent to `1` modulo `2`, the normalized
sum is `1 + 2(n-2r) exp(-π²T)` up to an absolute error bounded by
`C exp(-2π²T)`. For each fixed `n`, the same nonnegative `C` and the same
threshold for `T` work for every integer shift, with no growth restriction.
-/

namespace OMA.S_mo_16303

open Filter
open scoped BigOperators

noncomputable def sqNorm {n : ℕ} (x : Fin n → ℤ) : ℝ :=
  ∑ i : Fin n, (x i : ℝ) ^ 2

noncomputable def gaussianSum {n : ℕ} (T : ℝ) (a : Fin n → ℤ) : ℝ :=
  ∑' k : Fin n → ℤ, Real.exp (-(sqNorm k + sqNorm (k + a)) / (2 * T))

def oddCount {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => a i % 2 = 1)).card

theorem main : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ T in (atTop : Filter ℝ), ∀ a : Fin n → ℤ,
      |gaussianSum T a /
          (Real.rpow (Real.pi * T) ((n : ℝ) / 2) *
            Real.exp (-(sqNorm a) / (4 * T))) -
        (1 + 2 * ((n : ℝ) - 2 * (oddCount a : ℝ)) *
          Real.exp (-(Real.pi ^ 2 * T)))| ≤
        C * Real.exp (-(2 * Real.pi ^ 2 * T)) := by
  sorry

end OMA.S_mo_16303
