import Mathlib

/-!
# Determining a space of differentiability

Source: https://mathoverflow.net/questions/394413
Credit: @bufoproover

Let X be the real L² space for Lebesgue measure restricted to [0, π], and
let (eₙ) be an arbitrary orthonormal basis indexed by n = 0, 1, 2, … .
Let α be continuously differentiable on [0, π], with α(t) ≥ 1 there.
For each n and each s in [0, π], take the real solution uₙ(t,s) of
u''(t) + n² α(t) u(t) = 0 on [s, π], with u(s) = 0 and u'(s) = 1.
The solution condition uses a first derivative v with v(s) = 1 and with
the prescribed derivative of v on [s, π]. Derivatives are taken within
that interval, including at its endpoints. When s = π, the interval is
a singleton: the value of u there is zero, and the initial derivative
datum is assigned to v. Values outside the stated intervals are irrelevant.

For 0 ≤ s ≤ t ≤ π, define P(t,s)f by the L²-norm sum of
uₙ(t,s) ⟪f, eₙ⟫ eₙ over all n starting at zero. Determine explicitly the
space D₂ of f for which (t,s) ↦ P(t,s)f is twice continuously differentiable.
This means joint C² regularity within the closed time triangle, including
mixed time derivatives, with no differentiation in the spatial variable.
The characterization is that D₂ consists exactly of the f for which
∑ₙ n² |⟪f, eₙ⟫|² is finite, using the same basis and indexing.
-/

namespace OMA.S_mo_394413

open MeasureTheory

abbrev X : Type :=
  Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc 0 Real.pi))

def timeTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ Real.pi}

def IsPropagator (α : ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (s : ℝ), s ∈ Set.Icc 0 Real.pi →
    ∃ v : ℝ → ℝ,
      u n s s = 0 ∧ v s = 1 ∧
        ∀ t ∈ Set.Icc s Real.pi,
          HasDerivWithinAt (fun r => u n r s) (v t) (Set.Icc s Real.pi) t ∧
          HasDerivWithinAt v (-((n : ℝ) ^ 2 * α t * u n t s))
            (Set.Icc s Real.pi) t

noncomputable def P (e : HilbertBasis ℕ ℝ X) (u : ℕ → ℝ → ℝ → ℝ)
    (t s : ℝ) (f : X) : X :=
  tsum (fun n : ℕ => (u n t s * inner ℝ f (e n)) • e n)

theorem main :
    ∀ (e : HilbertBasis ℕ ℝ X) (α : ℝ → ℝ),
      ContDiffOn ℝ 1 α (Set.Icc 0 Real.pi) →
      (∀ t ∈ Set.Icc 0 Real.pi, 1 ≤ α t) →
      ∀ (u : ℕ → ℝ → ℝ → ℝ), IsPropagator α u →
        {f : X | ContDiffOn ℝ 2 (fun p : ℝ × ℝ => P e u p.1 p.2 f) timeTriangle} =
          {f : X | Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖inner ℝ f (e n)‖ ^ 2)} := by
  sorry

end OMA.S_mo_394413
