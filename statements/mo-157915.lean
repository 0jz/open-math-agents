import Mathlib

/-!
# Unit ball of smallest volume in a Hilbert geometry

Source: https://mathoverflow.net/questions/157915/unit-ball-of-smallest-volume-in-a-hilbert-geometry
Credit: @bufoproover

For each positive integer dimension `n`, let `K` range over all compact convex
subsets of `EuclideanSpace ℝ (Fin n)` with nonempty interior. For distinct
interior points `x` and `y`, the line through them meets the boundary at chord
endpoints `a` and `b`, ordered `a, x, y, b`. On the line parametrized by
`x + t • (y - x)`, these are the points at the infimum and supremum of the
parameters for which the point belongs to `K`. The Hilbert distance is one
half of the natural logarithm of `(|x-b| / |y-b|) * (|y-a| / |x-a|)`, with
Euclidean lengths in this formula. The distance from a point to itself is zero.

For every interior center, take the open ball of radius one in the Hilbert
metric. Its volume is the `n`-dimensional Hausdorff measure for that same
metric, with the normalization that agrees with Lebesgue measure in Euclidean
`n`-space.

Question 1 asks for the infimum of these volumes over all bodies and centers.
The source conjectures that it is the Euclidean `n`-dimensional unit-ball
volume. Question 2 asks for the supremum over the same bodies and centers.
The source proposes the hyperbolic `n`-dimensional unit-ball volume, at the
scale of the half-logarithm Klein metric. This is the Euclidean unit-ball
volume multiplied by `n` times the integral of `sinh(t)^(n-1)` from zero to one.
-/

namespace OMA.S_mo_157915

open Set MeasureTheory
open scoped ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def hilbertDist {n : ℕ} (K : Set (E n))
    (x y : interior K) : ℝ := by
  classical
  exact
    if x = y then 0
    else
      let v : E n := y.val - x.val
      let chord : Set ℝ := {t | x.val + t • v ∈ K}
      let a := x.val + sInf chord • v
      let b := x.val + sSup chord • v
      (1 / 2 : ℝ) *
        Real.log ((dist x.val b / dist y.val b) * (dist y.val a / dist x.val a))

noncomputable def euclideanUnitBallVolume (n : ℕ) : ℝ≥0∞ :=
  volume (Metric.ball (0 : E n) 1)

noncomputable def metricUnitBallVolume {X : Type*} [m : MetricSpace X]
    (n : ℕ) (x : X) : ℝ≥0∞ :=
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  Measure.euclideanHausdorffMeasure n (@Metric.ball X m.toPseudoMetricSpace x 1)

def hilbertUnitBallVolumes (n : ℕ) : Set ℝ≥0∞ :=
  {v | ∃ K : Set (E n), IsCompact K ∧ Convex ℝ K ∧
    ∃ (x : interior K) (m : MetricSpace (interior K)),
      (∀ y z : interior K, @dist _ m.toDist y z = hilbertDist K y z) ∧
      v = @metricUnitBallVolume (interior K) m n x}

noncomputable def hyperbolicUnitBallVolume (n : ℕ) : ℝ≥0∞ :=
  euclideanUnitBallVolume n *
    ENNReal.ofReal ((n : ℝ) * (∫ t in (0 : ℝ)..1, Real.sinh t ^ (n - 1)))

theorem main : ∀ n : ℕ, 0 < n →
    sInf (hilbertUnitBallVolumes n) = euclideanUnitBallVolume n ∧
    sSup (hilbertUnitBallVolumes n) = hyperbolicUnitBallVolume n := by
  sorry

end OMA.S_mo_157915
