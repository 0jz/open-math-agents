import Mathlib

/-!
# Convexity of polylogaritms

Source: https://mathoverflow.net/questions/130352
Credit: @bufoproover

Prove that w ↦ (−Li_{5/2}(−exp w))^(2/5) is convex on ℝ. More generally,
the source conjectures that for every real p ≥ 1, the function
w ↦ (−Li_p(−exp w))^(1/p) is convex on all of ℝ. The powers are real
powers, and convexity is not required to be strict. For these orders and
arguments, −Li_p(−exp w) is given by the Fermi–Dirac integral of
t^(p−1) / (exp(t−w) + 1) over t > 0 with respect to Lebesgue measure,
divided by Γ(p).

The source also asks whether the expansion c₁w + c₂/w + O(w⁻²), with
c₁, c₂ > 0, as w → +∞ suffices to guarantee convexity, and how to handle
the region outside the asymptotic regime. The first conjunct asks for
global convexity without assuming the expansion. The second conjunct
gives the negative answer to the sufficiency question: the expansion
alone does not force a real-valued function on ℝ to be convex on any
ray [W, +∞).
-/

namespace OMA.S_mo_130352

open MeasureTheory

noncomputable def negPolylogNegExp (p w : ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), Real.rpow t (p - 1) / (Real.exp (t - w) + 1)) /
    Real.Gamma p

theorem main :
    (∀ p : ℝ, 1 ≤ p →
      ConvexOn ℝ Set.univ (fun w : ℝ => Real.rpow (negPolylogNegExp p w) (1 / p))) ∧
    ¬ (∀ (f : ℝ → ℝ) (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
      Asymptotics.IsBigO Filter.atTop
        (fun w : ℝ => f w - (c₁ * w + c₂ / w))
        (fun w : ℝ => 1 / w ^ (2 : ℕ)) →
      ∃ W : ℝ, ConvexOn ℝ (Set.Ici W) f) := by
  sorry

end OMA.S_mo_130352
