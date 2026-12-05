import Mathlib

/-!
# Lattice parallelogram of minimal area containing convex lattice polygon

Source: https://mathoverflow.net/questions/209824
Credit: @bufoproover

What is the least real constant α such that every convex lattice polygon F
is contained in a lattice parallelogram P with A(P) ≤ α · A(F)?
The question gives 4 as an upper bound. The statement tests the proposed
value 2 from the discussion on the source page: 2 must satisfy the enclosure
bound for every F, and no smaller real constant may do so.

The lattice is ℤ × ℤ, embedded coordinatewise in ℝ × ℝ. A convex lattice
polygon is the convex hull of a finite set of lattice points and has positive
area. A lattice parallelogram is the convex hull of p, p + u, p + v, and
p + u + v, where p, u, and v are integer vectors and the determinant with
columns u and v is nonzero. There is no further restriction on the edge
vectors. Both regions include their boundaries, and A denotes planar
Lebesgue area.
-/

namespace OMA.S_mo_209824

open MeasureTheory
open scoped Matrix

noncomputable def latticePoint (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

noncomputable def area (F : Set (ℝ × ℝ)) : ℝ :=
  (volume : Measure (ℝ × ℝ)).real F

def IsLatticePolygon (F : Set (ℝ × ℝ)) : Prop :=
  0 < area F ∧
    ∃ s : Finset (ℤ × ℤ),
      F = convexHull ℝ (latticePoint '' (s : Set (ℤ × ℤ)))

def IsLatticeParallelogram (P : Set (ℝ × ℝ)) : Prop :=
  ∃ p u v : ℤ × ℤ,
    Matrix.det (!![u.1, v.1; u.2, v.2] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 ∧
      P = convexHull ℝ
        (latticePoint '' ({p, p + u, p + v, p + u + v} : Set (ℤ × ℤ)))

theorem main :
    IsLeast
      {a : ℝ | ∀ F : Set (ℝ × ℝ), IsLatticePolygon F →
        ∃ P : Set (ℝ × ℝ), IsLatticeParallelogram P ∧
          F ⊆ P ∧ area P ≤ a * area F}
      (2 : ℝ) := by
  sorry

end OMA.S_mo_209824
