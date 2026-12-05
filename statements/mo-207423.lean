import Mathlib

/-!
# What are minimal lines in complex geometry?

Source: https://mathoverflow.net/questions/207423
Credit: @bufoproover

Schwarz reflection across a real analytic arc is defined by conjugating
reflection across the real axis by a holomorphic chart taking the axis to
the arc. In the complexified plane, what are Pfeiffer's two minimal lines
through a point, and why are two points Schwarz symmetric precisely when
the crossed intersections of their minimal lines lie on the arc?

We work in null coordinates `u = x + iy` and `v = x - iy`, with `x` and `y`
now complex. A minimal line is a complex affine line with nonzero direction
`(dx, dy)` satisfying `dx² + dy² = 0`. The fixed-`u` and fixed-`v` lines
have Cartesian slopes `i` and `-i`, respectively.

Locally, a nonsingular conformal chart `T` in Pfeiffer's coordinates has
the form `(u, v) ↦ (A u, B v)`, with `A` and `B` holomorphic. The arc is
parametrized by `z ↦ T (z, z)` near the parameter `a`. Nonminimal tangency
at the base point means that both coordinate derivatives at `a` are
nonzero. The standard reflection in the complexified real axis swaps
`u` and `v`, so Schwarz reflection is `T ∘ Prod.swap ∘ T.symm`.

We shrink the parameter domain to an open disk `D` centered at `a`.
On the image of `D × D`, the arc is the graph of a holomorphic local
equivalence `f` with holomorphic inverse, and the conjugated reflection
is `(u, v) ↦ (f⁻¹ v, f u)`. Both points range over this image. Each crossed
intersection uses the fixed-`u` line through one point and the fixed-`v`
line through the other. Both intersections must lie on the local arc;
neither the points nor the intersections are required to be distinct.
-/

namespace OMA.S_mo_207423

open AffineSubspace Set

noncomputable def cartesian (p : ℂ × ℂ) : ℂ × ℂ :=
  ((p.1 + p.2) / 2, (p.1 - p.2) / (2 * Complex.I))

def minimalULine (p : ℂ × ℂ) : Set (ℂ × ℂ) :=
  {q | q.1 = p.1}

def minimalVLine (p : ℂ × ℂ) : Set (ℂ × ℂ) :=
  {q | q.2 = p.2}

def conformalChartAt
    (T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) (a : ℂ) : Prop :=
  ∃ (s : Set ℂ) (A B : ℂ → ℂ),
    IsOpen s ∧ a ∈ s ∧ (s ×ˢ s) ⊆ T.source ∧
    AnalyticOnNhd ℂ A s ∧ AnalyticOnNhd ℂ B s ∧
    deriv A a ≠ 0 ∧ deriv B a ≠ 0 ∧
    ∀ z ∈ s ×ˢ s, T z = (A z.1, B z.2)

theorem main :
    (∀ p : ℂ × ℂ, minimalULine p ≠ minimalVLine p) ∧
    (∀ (p d : ℂ × ℂ), d ≠ 0 →
      let e := cartesian d
      let L : Set (ℂ × ℂ) := ↑(affineSpan ℂ ({p, p + d} : Set (ℂ × ℂ)))
      (e.1 ^ 2 + e.2 ^ 2 = 0 ↔ L = minimalULine p ∨ L = minimalVLine p) ∧
      (L = minimalULine p ↔ e.1 ≠ 0 ∧ e.2 = Complex.I * e.1) ∧
      (L = minimalVLine p ↔ e.1 ≠ 0 ∧ e.2 = -Complex.I * e.1)) ∧
    (∀ (T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) (a : ℂ),
      conformalChartAt T a →
      ∃ (r : ℝ) (f : OpenPartialHomeomorph ℂ ℂ),
        let D := Metric.ball a r
        let C := (fun z : ℂ => T (z, z)) '' D
        let W := f.source ×ˢ f.target
        0 < r ∧
        (D ×ˢ D) ⊆ T.source ∧
        (fun z : ℂ × ℂ => T z) '' (D ×ˢ D) = W ∧
        AnalyticOnNhd ℂ (fun z => f z) f.source ∧
        AnalyticOnNhd ℂ (fun z => f.symm z) f.target ∧
        C = {p : ℂ × ℂ | p.1 ∈ f.source ∧ p.2 = f p.1} ∧
        ∀ p ∈ W,
          T (Prod.swap (T.symm p)) = (f.symm p.2, f p.1) ∧
          ∀ q ∈ W,
            (q = T (Prod.swap (T.symm p)) ↔
              ((minimalULine p ∩ minimalVLine q) ∩ C).Nonempty ∧
              ((minimalULine q ∩ minimalVLine p) ∩ C).Nonempty)) := by
  sorry

end OMA.S_mo_207423
