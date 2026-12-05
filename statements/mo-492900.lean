import Mathlib

/-!
# A functional equation related to a problem for Markov processes

Source: https://mathoverflow.net/questions/492900
Credit: @bufoproover

For real `z`, let `G(z) = P(Z > z)` for `Z ∼ N(0, 1)`. Thus `G` is the
standard Gaussian measure of the open upper ray `(z, ∞)`, converted to a real
number. Let `D` be the set of all continuous strictly decreasing functions
from `(0, ∞)` onto `(0, ∞)`.

Does there exist `g ∈ D` such that
`G(g⁻¹(t)) = G(h_g⁻¹(-t)) - G(h_g⁻¹(t))` for every real `t > 0`,
where `h_g(x) = x - g(x)` for `x > 0`?

For each `g ∈ D`, the function `h_g` is continuous and strictly increasing
from `(0, ∞)` onto `ℝ`, so its inverse is defined on all of `ℝ`. The positive
reals carry the inherited order and topology. Both bijections are represented
by equivalences, with the equivalence for `h_g` required to agree pointwise
with `x ↦ x - g(x)`. The source notes that the two sides agree in the limits
as `t` decreases to zero and as `t` tends to infinity for every `g ∈ D`;
a solution must satisfy the equation at every strictly positive `t`.
-/

namespace OMA.S_mo_492900

abbrev PosReal := ↥(Set.Ioi (0 : ℝ))

noncomputable def G (z : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1 (Set.Ioi z)).toReal

theorem main :
    ∃ g : PosReal ≃ PosReal,
      Continuous (g : PosReal → PosReal) ∧
      StrictAnti (g : PosReal → PosReal) ∧
      ∃ h : PosReal ≃ ℝ,
        (∀ x : PosReal, h x = (x : ℝ) - (g x : ℝ)) ∧
        ∀ (t : ℝ) (ht : 0 < t),
          G (g.symm ⟨t, ht⟩ : ℝ) =
            G (h.symm (-t) : ℝ) - G (h.symm t : ℝ) := by
  sorry

end OMA.S_mo_492900
