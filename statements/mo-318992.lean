import Mathlib

/-!
# MO 318992: Friedlander-Iwaniec, flipping moduli: summing over `c` and `m`

Source: https://mathoverflow.net/questions/318992
Credit: @mjkang-estrella

The question. In Section 12 (Flipping moduli) of Friedlander and Iwaniec, The polynomial
`X^2 + Y^4` captures its primes, the sum `V(f,g)` over pairs `(r₁, s₁), (r₂, s₂)` with
`R ≤ r ≤ 2R` is split by `c = gcd(r₁, r₂)` and Moebius inversion as
`V(f,g) = ∑_c ∑_{m ∣ c} μ(m) V_{c,m}(f,g)` (12.8). After (12.16) each piece is bounded by
`V_{c,m} ≪ {(c m)^{-1/2} X₁ + [c^{-3/2} m X₂ + X₃]} ∑_{r,s} |α_{cr,s}|^2` with
`X₁ = (DHRS)^{1/2} (2 log 2RS)^3`, `X₂ = D^{-1} (RS)^{3/2} (RS)^ε`,
`X₃ = (R S^{3/4} + S R^{3/4}) (RS)^ε`, and the paper says that summing over `m` and `c` gives
`V(f,g) ≤ H ∑_r ∑_s τ(r) |α_{r,s}|^2` with `H ≪ X₁ log 2RS + X₂ + X₃` (up to `(RS)^ε`). The asker
asks how this summation works and over which range `c` varies; their own attempt (bounding
`∑_c ∑_{m ∣ c} μ(m) (c m)^{-1/2}` by `log 2R`) does not work.

What is formalized: exactly this summation step. `c` runs over `1 ≤ c ≤ 2R` (it is the gcd of
`r₁, r₂ ∈ [R, 2R]`, and `c r ∈ [R, 2R]` in `α_{cr,s}`), `m` over the divisors of `c`. The pieces
`V c m` are arbitrary complex numbers satisfying the bound after (12.16), with the implied
constant absorbed into the nonnegative coefficients `A, B, E` (standing for `X₁, X₂, X₃`):
`‖V c m‖ ≤ (A (c m)^{-1/2} + B c^{-3/2} m + E) ∑_{r ≤ 2R} ∑_{s ∈ T} |α_{cr,s}|^2`, where the
coefficients `α_{r,s}` vanish unless `R ≤ r ≤ 2R` and `T` is the finite range of `s`. The statement
`main` says: for every `ε > 0` there is a constant `K` depending only on `ε` such that
`|∑_{c ≤ 2R} ∑_{m ∣ c} μ(m) V c m| ≤ K (A + B + E (2R)^ε) ∑_{R ≤ r ≤ 2R} ∑_{s ∈ T} τ(r) |α_{r,s}|^2`.
So `H ≪_ε X₁ + X₂ + X₃ (2R)^ε`, which is within the paper's bound for `H` (the extra `(2R)^ε` is
absorbed by renaming `ε`, and the paper's extra logarithm is not even needed). The intended proof
shows how: take absolute values (`|μ(m)| ≤ 1`, so the signs are not used), interchange the sums so
that for fixed `r' = c r` the gcd `c` runs over the divisors of `r'`, keep the weights
`|α_{r',s}|^2`, and use `∑_{m ∣ c} (c m)^{-1/2} ≤ τ(c) c^{-1/2} ≪ 1`, `∑_{m ∣ c} c^{-3/2} m ≤ τ(c)
c^{-1/2} ≪ 1` and `∑_{c ∣ r'} τ(c) ≤ τ(r')^2 ≪_ε τ(r') r'^ε`; the divisor sum over `c ∣ r'` is where
the weight `τ(r)` comes from.

Translation choices.
* `μ` is `ArithmeticFunction.moebius` cast to `ℂ`; `τ(r)` is the number of divisors of `r`.
* `(c m)^{-1/2}` is `1 / √(c m)` and `c^{-3/2} m` is `m / (c √c)`.
* `≪` with `(RS)^ε` is read as: for each `ε > 0` a constant depending only on `ε`, uniform in `R`,
  the range `T` of `s`, the coefficients `α` and the pieces `V`.

Status on MathOverflow: the question has no answer there.
-/

namespace OMA.S_mo_318992

open ArithmeticFunction Finset

/-- Summing the (12.16)-type bound for `V_{c,m}` over `m ∣ c` and `1 ≤ c ≤ 2R` gives a bound with
weights `τ(r) |α_{r,s}|^2` and factor `≪_ε A + B + E (2R)^ε`. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (R : ℕ) (T : Finset ℕ) (α : ℕ → ℕ → ℂ)
    (V : ℕ → ℕ → ℂ) (A B E : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ E →
    (∀ r s, α r s ≠ 0 → R ≤ r ∧ r ≤ 2 * R) →
    (∀ c ∈ Icc 1 (2 * R), ∀ m ∈ c.divisors,
      ‖V c m‖ ≤ (A / Real.sqrt ((c : ℝ) * m) + B * m / ((c : ℝ) * Real.sqrt c) + E) *
        ∑ r ∈ Icc 1 (2 * R), ∑ s ∈ T, ‖α (c * r) s‖ ^ 2) →
    ‖∑ c ∈ Icc 1 (2 * R), ∑ m ∈ c.divisors, (moebius m : ℂ) * V c m‖ ≤
      K * (A + B + E * (2 * R : ℝ) ^ ε) *
        ∑ r ∈ Icc R (2 * R), ∑ s ∈ T, (r.divisors.card : ℝ) * ‖α r s‖ ^ 2 := by
  sorry

end OMA.S_mo_318992
