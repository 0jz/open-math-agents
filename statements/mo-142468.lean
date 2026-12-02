import Mathlib

/-!
# congruences of level 1 and level p modular forms

Source: https://mathoverflow.net/questions/142468
Credit: @bufoproover

For every prime `p` and every integer weight `k ≥ p + 1`, is every modular form
of weight `k` on `SL₂(ℤ)` congruent modulo `p` to some modular form of weight
`k - (p - 1)` on `Γ₀(p)`? The source expects an affirmative answer. It
attributes the case `k = p + 1` to Serre and reports the case
`p ≡ 11 mod 12` and `k ≥ p + 5`; neither case restricts the general question.

The forms are classical holomorphic modular forms with trivial character,
not necessarily cusp forms. The group `Γ₀(p)` consists of the matrices in
`SL₂(ℤ)` whose lower-left entry is divisible by `p`. Congruence means that the
formal expansions at infinity in `q = exp(2πiz)` have the same reduction
coefficient by coefficient, starting with the constant term at index `0`.
The coefficients of both expansions are taken to be p-integral rationals,
meaning their reduced denominators are prime to `p`. Equality after
reduction is expressed by cross-multiplying those denominators modulo `p`.
-/

namespace OMA.S_mo_142468

def HasPIntegralQExpansion (p : ℕ) (f : UpperHalfPlane → ℂ)
    (a : ℕ → ℚ) : Prop :=
  ∀ n : ℕ,
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 f) = (a n : ℂ) ∧
      p.Coprime (a n).den

theorem main :
    ∀ (p : ℕ), p.Prime →
    ∀ (k : ℤ), (p : ℤ) + 1 ≤ k →
    ∀ (f : ModularForm
      ((CongruenceSubgroup.Gamma 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
      (a : ℕ → ℚ),
      HasPIntegralQExpansion p ⇑f a →
      ∃ (g : ModularForm
        ((CongruenceSubgroup.Gamma0 p).map (Matrix.SpecialLinearGroup.mapGL ℝ))
        (k - ((p : ℤ) - 1))) (b : ℕ → ℚ),
        HasPIntegralQExpansion p ⇑g b ∧
          ∀ n : ℕ, Int.ModEq (p : ℤ)
            ((a n).num * ((b n).den : ℤ))
            ((b n).num * ((a n).den : ℤ)) := by
  sorry

end OMA.S_mo_142468
