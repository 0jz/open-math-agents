import Mathlib

/-!
# Is this inequality true?

Source: https://mathoverflow.net/questions/185382
Credit: @bufoproover

Let Ω be a bounded domain with smooth boundary in ℝᵈ, for any positive
integer d. Let S consist of the real-valued C² functions on the closure of Ω
whose outward normal derivative vanishes on the boundary. Fix Φ ∈ S with
Φ(x) > 0 at every point of the closure. Is there a real δ > 0 such that
f(u) = ∫_Ω (u (ΔΦ / Φ) + Φ (Δu / u)) dx is nonnegative for every
u ∈ Bδ(Φ) = {u ∈ S : ‖u − Φ‖_{C¹} < δ}? The source notes that f(Φ) = 0
and that f(Φ + ε) ≥ 0 for small constant perturbations ε, and asks for a
proof, a counterexample, or a possible approach. ([mathoverflow.net](https://mathoverflow.net/questions/185382/is-this-inequality-true))

A domain is a nonempty connected open set. Near each boundary point, Ω is
the negative set of a smooth local defining function that vanishes and has
nonzero gradient at that point. The outward unit normal is the normalized
gradient of that function. Functions on the closure are represented by
ambient functions with C² regularity required only within the closure.
The normal derivative uses the derivative within the closure. The C¹ norm
is the sum of the supremum of the absolute value and the supremum of the
operator norm of the first derivative, both over the closure. The
Laplacian is the sum of the second coordinate derivatives on the open
domain, and dx is Lebesgue measure. Since Φ has a positive minimum on the
closure, any witnessing radius can be shrunk so that every function in the
ball is positive on the closure. Lean's totalized division therefore does
not change the existence question.
-/

namespace OMA.S_mo_185382

open Set MeasureTheory
open scoped ContDiff

abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)

def SmoothOutwardNormal {d : ℕ} (Ω : Set (Eucl d)) (ν : Eucl d → Eucl d) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Eucl d → ℝ),
    0 < r ∧
    ContDiffOn ℝ ∞ ρ (Metric.ball p r) ∧
    ρ p = 0 ∧
    gradient ρ p ≠ 0 ∧
    Ω ∩ Metric.ball p r = {x | x ∈ Metric.ball p r ∧ ρ x < 0} ∧
    ν p = ‖gradient ρ p‖⁻¹ • gradient ρ p

def neumannClass {d : ℕ} (Ω : Set (Eucl d)) (ν : Eucl d → Eucl d) :
    Set (Eucl d → ℝ) :=
  {u | ContDiffOn ℝ 2 u (closure Ω) ∧
    ∀ p ∈ frontier Ω, fderivWithin ℝ u (closure Ω) p (ν p) = 0}

noncomputable def cOneNorm {d : ℕ} (Ω : Set (Eucl d)) (v : Eucl d → ℝ) : ℝ :=
  sSup ((fun x => ‖v x‖) '' closure Ω) +
    sSup ((fun x => ‖fderivWithin ℝ v (closure Ω) x‖) '' closure Ω)

theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (Ω : Set (Eucl d)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
        ∀ (ν : Eucl d → Eucl d), SmoothOutwardNormal Ω ν →
          ∀ Φ ∈ neumannClass Ω ν, (∀ x ∈ closure Ω, 0 < Φ x) →
            ∃ δ : ℝ, 0 < δ ∧
              ∀ u ∈ neumannClass Ω ν, cOneNorm Ω (u - Φ) < δ →
                0 ≤ (∫ x in Ω,
                  (u x * (Laplacian.laplacian Φ x / Φ x) +
                    Φ x * (Laplacian.laplacian u x / u x)) ∂volume) := by
  sorry

end OMA.S_mo_185382
