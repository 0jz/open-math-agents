import Mathlib

/-!
# Tiling with incommensurate triangles

Source: https://mathoverflow.net/questions/307130
Credit: @bufoproover

Give an effective scheme for the corner coordinates of a tiling of the
Euclidean plane by pairwise incommensurate triangles, with every vertex in
ℤ². Two distinct tiles must have different areas, and no side length or
interior vertex angle of either tile may equal one of the other tile.
Repetitions within a single tile are not forbidden.

An effective scheme is a finite program that, given a tile index n ∈ ℕ,
a vertex index i ∈ {0, 1, 2}, and a coordinate index c ∈ {0, 1}, halts
and returns the corresponding integer coordinate. Tile numbering starts
at zero. The program uses nested `Nat.pair` for its input and Mathlib's
integer encoding for its output.

Each tile is the closed convex hull of its three noncollinear vertices.
The tiles cover the whole plane and have pairwise disjoint interiors;
they need not meet face to face or follow the suggested spiral. Side i
joins vertices i and i + 1, and the angle at i is the unoriented angle
between the segments from i to i + 1 and from i to i + 2, with vertex
indices taken modulo three. Area is planar Lebesgue measure. The source
also suggests a higher-dimensional analogue without specifying which
simplex angles to compare; the question here is the planar one.
-/

namespace OMA.S_mo_307130

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Incommensurate (s t : Affine.Triangle ℝ Plane) : Prop :=
  MeasureTheory.volume s.closedInterior ≠ MeasureTheory.volume t.closedInterior ∧
    ∀ i j : Fin 3,
      dist (s.points i) (s.points (i + 1)) ≠
        dist (t.points j) (t.points (j + 1)) ∧
      EuclideanGeometry.angle (s.points (i + 1)) (s.points i) (s.points (i + 2)) ≠
        EuclideanGeometry.angle (t.points (j + 1)) (t.points j) (t.points (j + 2))

theorem main :
    ∃ (program : Nat.Partrec.Code) (coords : ℕ → Fin 3 → Fin 2 → ℤ)
      (T : ℕ → Affine.Triangle ℝ Plane),
      (∀ (n : ℕ) (i : Fin 3) (c : Fin 2),
        program.eval (Nat.pair n (Nat.pair i.val c.val)) =
          Part.some (Encodable.encode (coords n i c))) ∧
      (∀ (n : ℕ) (i : Fin 3),
        (T n).points i = WithLp.toLp 2 (fun c : Fin 2 => (coords n i c : ℝ))) ∧
      (⋃ n : ℕ, (T n).closedInterior) = Set.univ ∧
      (∀ m n : ℕ, m ≠ n →
        Disjoint (interior (T m).closedInterior) (interior (T n).closedInterior) ∧
        Incommensurate (T m) (T n)) := by
  sorry

end OMA.S_mo_307130
