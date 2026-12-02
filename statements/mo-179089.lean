import Mathlib

/-!
# Linear transformation of a polyhedral cone

Source: https://mathoverflow.net/questions/179089
Credit: @bufoproover

Let C be a polyhedral cone in ℝᵐ with an H-representation by A and a
V-representation by R: C consists both of the vectors x with Ax ≤ 0 and
of the vectors Ry with y ≥ 0. The pair (A, R) is a double description
(DD) pair for C. For a linear transformation T : ℝᵐ → ℝⁿ with m ≥ n,
find a DD pair (A', R') for the image C' = {Tx : x ∈ C}. The generator
matrix is R' = TR. Rather than obtaining A' numerically from TR, the
question asks for an algebraic description using A and a pseudoinverse
of T.

All matrices are finite and real, and all vector inequalities are
coordinatewise. An index of type Fin d runs from 0 through d − 1 and
is empty when d = 0. There is no surjectivity assumption on T and no
irredundancy requirement on either representation.

Use a generalized inverse S satisfying TST = T, and let the columns
of N span the kernel of T. Take the rows of L to generate, by
nonnegative linear combinations, the cone of nonnegative row
multipliers λ such that λAN = 0. Form A' by stacking LAS,
E = I − TS, and −E, with rows indexed by the corresponding disjoint
sum. The last two blocks impose Ez = 0, so that the represented
vectors lie in the image of T. The resulting pair (A', TR) must
represent exactly C' in both descriptions.
-/

namespace OMA.S_mo_179089

def IsDDPair {ι κ ρ : Type} [Fintype ι] [Fintype ρ]
    (C : Set (ι → ℝ)) (A : Matrix κ ι ℝ) (R : Matrix ι ρ ℝ) : Prop :=
  C = Set.preimage A.mulVec (Set.Iic 0) ∧
  C = Set.image R.mulVec (Set.Ici 0)

theorem main :
    ∀ (m n p q : ℕ), n ≤ m →
      ∀ (C : Set (Fin m → ℝ))
        (A : Matrix (Fin p) (Fin m) ℝ)
        (R : Matrix (Fin m) (Fin q) ℝ)
        (T : Matrix (Fin n) (Fin m) ℝ),
        IsDDPair C A R →
          ∃ (S : Matrix (Fin m) (Fin n) ℝ) (k r : ℕ)
            (N : Matrix (Fin m) (Fin k) ℝ)
            (L : Matrix (Fin r) (Fin p) ℝ),
            (T * S) * T = T ∧
            LinearMap.range (Matrix.toLin' N) = LinearMap.ker (Matrix.toLin' T) ∧
            {l : Fin p → ℝ | 0 ≤ l ∧ Matrix.vecMul l (A * N) = 0} =
              Set.image L.transpose.mulVec (Set.Ici 0) ∧
            (let E : Matrix (Fin n) (Fin n) ℝ := 1 - T * S
             let A' := Matrix.fromRows ((L * A) * S) (Matrix.fromRows E (-E))
             IsDDPair (Set.image T.mulVec C) A' (T * R)) := by
  sorry

end OMA.S_mo_179089
