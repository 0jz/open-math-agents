import Mathlib

/-!
# Polygonal Venn diagrams

Source: https://mathoverflow.net/questions/168266
Credit: @bufoproover

Suppose that the interiors of n m-sided planar simple closed polygons generate
a σ-algebra A on the whole Euclidean plane. What is the largest number of atoms
A can have? Failing an exact answer, give good bounds.

Here n is a natural number, including zero, and m is at least three. The
polygons are indexed by `Fin n`, and each polygon has m distinct vertices
indexed by `Fin m` in cyclic order, starting at zero. Each side is the closed
line segment to the next vertex, with the last vertex joined to the first.
Two distinct sides of the same polygon may meet only at a common endpoint.
Consecutive collinear sides are allowed under that condition. No restrictions
are imposed on how different polygons meet, and polygons may coincide.

The interior is the bounded connected component of the complement of the
polygonal boundary, so a point on a polygon's boundary is not in that polygon's
interior. An atom is a minimal nonempty member of A. Equivalently, there is
one atom for each interior-membership pattern realized by a point of the
plane. This counts a pattern only once even if its set of points is
disconnected, and includes patterns realized only on polygon boundaries.

The theorem takes the bounds alternative: the greatest attainable atom count
lies between `1 + n * (n + 1) / 2` and `min (2 ^ n) (1 + 2 * (n * m) ^ 2)`,
inclusive.
-/

namespace OMA.S_mo_168266

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsSimplePolygon {m : ℕ} (p : Polygon Plane m) : Prop :=
  Function.Injective p.vertices ∧
    ∀ i j : Fin m, i ≠ j →
      Polygon.edgeSet ℝ p i ∩ Polygon.edgeSet ℝ p j ⊆
        ({p.vertices i, p.vertices (finRotate m i)} : Set Plane) ∩
          {p.vertices j, p.vertices (finRotate m j)}

def polygonInterior {m : ℕ} (p : Polygon Plane m) : Set Plane :=
  let U : Set Plane := (Polygon.boundary ℝ p)ᶜ
  {x | x ∈ U ∧ Bornology.IsBounded (connectedComponentIn U x)}

noncomputable def atomCount {n m : ℕ} (p : Fin n → Polygon Plane m) : ℕ :=
  Set.ncard {b : Fin n → Bool | ∃ x : Plane, ∀ i : Fin n,
    b i = true ↔ x ∈ polygonInterior (p i)}

def attainableCounts (n m : ℕ) : Set ℕ :=
  {k | ∃ p : Fin n → Polygon Plane m,
    (∀ i, IsSimplePolygon (p i)) ∧ atomCount p = k}

theorem main :
    ∀ (n m : ℕ), 3 ≤ m →
      ∃ k : ℕ, IsGreatest (attainableCounts n m) k ∧
        1 + n * (n + 1) / 2 ≤ k ∧
        k ≤ min (2 ^ n) (1 + 2 * (n * m) ^ 2) := by
  sorry

end OMA.S_mo_168266
