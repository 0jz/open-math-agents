import Mathlib

/-!
# Equivalence of local and global geodesics in projective spaces

Source: https://mathoverflow.net/questions/229041
Credit: @bufoproover

Let d be a real-valued metric on ℝⁿ that induces the Euclidean topology
and makes ℝⁿ a length space: the distance between any two points is the
infimum of the d-lengths of continuous paths joining them. A continuous
curve is a geodesic if it locally minimizes length. Call (ℝⁿ, d) a
projective space if every straight line is a geodesic.

Must every straight segment in such a space minimize length globally?
The affirmative statement is that for every pair x, y, including x = y,
the distance d(x, y) equals the d-length of the segment from x to y.

The dimension n ranges over ℕ, and coordinates are indexed by Fin n.
Paths for the length-space condition are parametrized on [0, 1].
Lengths are total variations in the metric d, with value ∞ allowed.
Each straight line is parametrized on ℝ by the affine line map through
two distinct points, and the segment from x to y uses the affine line
map from x to y restricted to [0, 1]. Local minimality means that each
parameter has an open interval around it in which every closed
subinterval has length equal to the distance between its images at the
endpoints. Neither uniqueness nor a uniform neighborhood size is assumed.
-/

namespace OMA.S_mo_229041

noncomputable def curveLength {X : Type*} (m : MetricSpace X)
    (γ : ℝ → X) (a b : ℝ) : ENNReal :=
  letI : MetricSpace X := m
  eVariationOn γ (Set.Icc a b)

def IsLengthMetric {X : Type*} (m : MetricSpace X) : Prop :=
  letI : MetricSpace X := m
  ∀ x y : X, edist x y =
    ⨅ γ : Path x y, curveLength m (fun t => γ.extend t) 0 1

def LocallyLengthMinimizing {X : Type*} (m : MetricSpace X)
    (γ : ℝ → X) : Prop :=
  ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧
    ∀ s ∈ Set.Ioo (t - ε) (t + ε), ∀ u ∈ Set.Ioo (t - ε) (t + ε),
      s ≤ u → curveLength m γ s u = m.toPseudoMetricSpace.edist (γ s) (γ u)

theorem main :
    ∀ (n : ℕ) (m : MetricSpace (EuclideanSpace ℝ (Fin n))),
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin n))) →
      IsLengthMetric m →
      (∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y →
        LocallyLengthMinimizing m (fun t => AffineMap.lineMap x y t)) →
      ∀ x y : EuclideanSpace ℝ (Fin n),
        m.toPseudoMetricSpace.edist x y =
          curveLength m (fun t => AffineMap.lineMap x y t) 0 1 := by
  sorry

end OMA.S_mo_229041
