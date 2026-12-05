import Mathlib

/-!
# Dodecahedron deformation II

Source: https://mathoverflow.net/questions/402907
Credit: @bufoproover

Can a dodecahedron be deformed into a great stellated dodecahedron while
maintaining the number of dimensions each element occupies?

In this follow-up, the starting solid is the convex regular dodecahedron.
A deformation is a continuous path of labeled vertex configurations in
Euclidean three-space, parametrized by the closed interval [0, 1].
Vertices are indexed from 0 to 19 and faces from 0 to 11. Each row of the
face table lists five vertex labels in boundary order, with positions
indexed from 0 to 4 modulo 5. The edges are the unordered pairs of
consecutive labels in these rows, including the pair across the end of
each row. These incidences are fixed throughout the path.

The coordinate table gives the convex regular dodecahedron at parameter
(1 + √5) / 2 and the great stellated dodecahedron at parameter
(1 - √5) / 2, with the same face rows giving pentagons at the first
endpoint and pentagrams at the second. The final labels may be matched
by any permutation taking face rows to face rows up to cyclic shift or
reversal. The endpoint coordinates fix scale and placement; a reflected
placement is also covered since central inversion is a symmetry and
its action on the labels is an allowed permutation.

At every time, each vertex is a point, each edge is a segment of
positive length, each face has affine dimension exactly two, and the
full vertex set has affine dimension exactly three. No affine dimension
condition is imposed on any other subset of labels. Intersections and
coincidences are allowed insofar as they do not violate these conditions.
The statement asserts that such a path exists.
-/

namespace OMA.S_mo_402907

abbrev Point := EuclideanSpace ℝ (Fin 3)

abbrev Configuration := Fin 20 → Point

def face : Fin 12 → Fin 5 → Fin 20 :=
  ![![0, 8, 1, 17, 16],
    ![2, 9, 3, 19, 18],
    ![4, 10, 5, 17, 16],
    ![6, 11, 7, 19, 18],
    ![0, 12, 2, 9, 8],
    ![4, 13, 6, 11, 10],
    ![1, 14, 3, 9, 8],
    ![5, 15, 7, 11, 10],
    ![0, 16, 4, 13, 12],
    ![1, 17, 5, 15, 14],
    ![2, 18, 6, 13, 12],
    ![3, 19, 7, 15, 14]]

noncomputable def vertices (b : ℝ) : Configuration :=
  let a := b - 1
  let coords : Fin 20 → Fin 3 → ℝ :=
    ![![1, 1, 1], ![-1, 1, 1], ![1, -1, 1], ![-1, -1, 1],
      ![1, 1, -1], ![-1, 1, -1], ![1, -1, -1], ![-1, -1, -1],
      ![0, a, b], ![0, -a, b], ![0, a, -b], ![0, -a, -b],
      ![b, 0, a], ![b, 0, -a], ![-b, 0, a], ![-b, 0, -a],
      ![a, b, 0], ![-a, b, 0], ![a, -b, 0], ![-a, -b, 0]]
  fun i => WithLp.toLp 2 (coords i)

def PreservesIncidence (σ : Equiv.Perm (Fin 20)) : Prop :=
  ∀ f : Fin 12, ∃ (g : Fin 12) (s : Fin 5),
    (∀ k : Fin 5, σ (face f k) = face g (s + k)) ∨
    (∀ k : Fin 5, σ (face f k) = face g (s - k))

noncomputable def affineDim (s : Set Point) : ℕ :=
  Module.finrank ℝ ↥(affineSpan ℝ s).direction

def HasRequiredDimensions (p : Configuration) : Prop :=
  (∀ (f : Fin 12) (k : Fin 5), p (face f k) ≠ p (face f (k + 1))) ∧
  (∀ f : Fin 12, affineDim (Set.range (fun k : Fin 5 => p (face f k))) = 2) ∧
  affineDim (Set.range p) = 3

theorem main :
    ∃ σ : Equiv.Perm (Fin 20), PreservesIncidence σ ∧
      ∃ γ : Path (vertices ((1 + Real.sqrt 5) / 2))
          (fun i => vertices ((1 - Real.sqrt 5) / 2) (σ i)),
        ∀ t : unitInterval, HasRequiredDimensions (γ t) := by
  sorry

end OMA.S_mo_402907
