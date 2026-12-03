import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Norm.Defs

/-!
# How to relate a pair of 3 × 3 boxes of integers with a ternary norm form?

Source: https://mathoverflow.net/questions/286457

The box conventions are those of equations (3) and (4) in Bhargava's
*Higher Composition Laws II*. In the normal order basis `(1, ω, θ)`, the entries
of `A` and `B` are the θ and ω coordinates of the basis products of the two
fractional ideals. A rational basis specifies its integral lattice by its
integer span. Stability under the order is tested on the lattice bases.
The ambient reduced cubic algebra includes cubic fields and the other
nondegenerate cubic algebras in the correspondence.

The statement gives a polynomial computed solely from the entries of the two
integer matrices and identifies it with the normalized norm form of the first
ideal in its box basis. The normalization divides the algebra norm by the
positive determinant of that ideal's basis relative to the order basis, the
fractional ideal norm. The formula works for both invertible and noninvertible
fractional ideals occurring in balanced pairs, with no invertibility condition
on either input matrix. The choice of the first ideal corresponds to using the
rows of the two matrices.
-/

namespace OMA.S_mo_286457

open scoped Matrix
open Matrix Module

abbrev Box (R : Type*) := Matrix (Fin 3) (Fin 3) R

/-- Recover the constant-coordinate matrix of the basis products. -/
def constantSlice {R : Type*} [CommRing R] (A B : Box R) : Box R :=
  (A.adjugate * B).trace • B - B * A.adjugate * B

/-- Columns of products with the second ideal basis, in order coordinates. -/
def productMatrix {R : Type*} [CommRing R] (A B : Box R) (x : Fin 3 → R) : Box R :=
  Matrix.of ![x ᵥ* constantSlice A B, x ᵥ* B, x ᵥ* A]

/-- The ternary form given by the determinant of the matrix of products. -/
noncomputable def normForm (A B : Box ℤ) : MvPolynomial (Fin 3) ℤ :=
  (productMatrix (A.map MvPolynomial.C) (B.map MvPolynomial.C) MvPolynomial.X).det

/-- The integer span of this basis is stable under the integer span of the order basis. -/
def IsIdealBasis {K : Type*} [CommRing K] [Algebra ℚ K]
    (r s : Basis (Fin 3) ℚ K) : Prop :=
  ∀ i j, r i * s j ∈ Submodule.span ℤ (Set.range s)

/-- The normal order basis and the based balanced pair giving the box. -/
structure Represents {K : Type*} [CommRing K] [Algebra ℚ K]
    (r α β : Basis (Fin 3) ℚ K) (a b c d : ℤ) (A B : Box ℤ) : Prop where
  basis_one : r 0 = 1
  omega_theta : r 1 * r 2 = (-(a : ℚ) * d) • r 0
  omega_sq : r 1 * r 1 = (-(a : ℚ) * c) • r 0 + (b : ℚ) • r 1 - (a : ℚ) • r 2
  theta_sq : r 2 * r 2 = (-(b : ℚ) * d) • r 0 + (d : ℚ) • r 1 - (c : ℚ) • r 2
  left_ideal : IsIdealBasis r α
  right_ideal : IsIdealBasis r β
  positive_orientation : 0 < (r.toMatrix α).det
  balanced : (r.toMatrix α).det * (r.toMatrix β).det = 1
  products : ∃ C : Box ℤ, ∀ i j,
    α i * β j = (C i j : ℚ) • r 0 + (B i j : ℚ) • r 1 + (A i j : ℚ) • r 2

/-- The entrywise construction recovers the norm form for every associated balanced pair. -/
theorem main :
    ∀ (A B : Box ℤ) (K : Type*) [CommRing K] [IsReduced K] [Algebra ℚ K]
      (r α β : Basis (Fin 3) ℚ K) (a b c d : ℤ), Represents r α β a b c d A B →
      ∀ x : Fin 3 → ℚ,
        MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x (normForm A B) =
          Algebra.norm ℚ (∑ i, x i • α i) / (r.toMatrix α).det := by sorry

end OMA.S_mo_286457
