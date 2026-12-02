import Mathlib

/-!
# when upper triangular matrix modulo prime ideals implies upper triangular?

Source: https://mathoverflow.net/questions/132400
Credit: @bufoproover

Let p be a prime and E a finite field extension of ℚₚ. Let 𝒪 be its ring
of integers, taken to be the integral closure of ℤₚ in E, and let A be a
reduced Noetherian local 𝒪-algebra, complete for the topology defined by
its maximal ideal 𝔪.

Let M be in GLₙ(A). Suppose that for every prime ideal P of A of height
one, the entrywise reduction of M modulo P is conjugate in GLₙ(A/P) to
an upper triangular matrix. The question asks for a sufficient condition
on M, preferably one depending only on M modulo 𝔪, for M to be
conjugate in GLₙ(A) to an upper triangular matrix.

The condition suggested by the author in the comments is that M modulo
𝔪 is conjugate over A/𝔪 to an upper triangular matrix with pairwise
distinct diagonal entries. This is expressed by requiring its
characteristic polynomial to be a product of n distinct monic linear
factors over A/𝔪. Rows and columns are indexed by `Fin n` in increasing
order, for n a natural number. A conjugating matrix must be invertible
over the indicated ring; the resulting entries below the diagonal must
all vanish.
-/

namespace OMA.S_mo_132400

open scoped BigOperators

def Triangularizable {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) R) : Prop :=
  ∃ S : Matrix.GeneralLinearGroup (Fin n) R,
    (↑(S * M * S⁻¹) : Matrix (Fin n) (Fin n) R).BlockTriangular id

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (E : Type*) [Field E]
      [Algebra (Padic p) E] [FiniteDimensional (Padic p) E],
    letI : Algebra (PadicInt p) E :=
      ((algebraMap (Padic p) E).comp (algebraMap (PadicInt p) (Padic p))).toAlgebra
    ∀ (A : Type*) [CommRing A] [IsReduced A] [IsNoetherianRing A] [IsLocalRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
      [Algebra ↥(integralClosure (PadicInt p) E) A]
      (n : ℕ) (M : Matrix.GeneralLinearGroup (Fin n) A),
      (∀ P : Ideal A, P.IsPrime → P.height = 1 →
        Triangularizable (Units.map (RingHom.mapMatrix (Ideal.Quotient.mk P)).toMonoidHom M)) →
      (∃ a : Fin n → IsLocalRing.ResidueField A, Function.Injective a ∧
        (M.val.map (IsLocalRing.residue A)).charpoly =
          ∏ i : Fin n,
            ((Polynomial.X : Polynomial (IsLocalRing.ResidueField A)) -
              Polynomial.C (R := IsLocalRing.ResidueField A) (a i))) →
      Triangularizable M := by
  sorry

end OMA.S_mo_132400
