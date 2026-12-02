import Mathlib

/-!
# A ring-theoretic characterisation of symmetric algebras over finite fields

Source: https://mathoverflow.net/questions/289045

Let `R` be a finite-dimensional algebra over a field `k`, with Jacobson radical `J`, top
`R̄ = R / J` and left socle `S = soc(_R R)`. W. Murray (Nakayama automorphisms of Frobenius
algebras, arXiv:1402.4559, Theorem 7) proves that when `k` is infinite, `R` is a symmetric
`k`-algebra if and only if `S ≅ R̄` as `(R, R)`-bimodules and the commutator subspace `[R, R]`
contains no nonzero left ideal of `R`. The forward implication holds over every field, and the
paper states that it does not know whether the converse holds when `k` is finite. The source
asks whether this open direction has been settled.

**Question.** Let `k` be a finite field and `R` a finite-dimensional `k`-algebra with
`soc(_R R) ≅ R / J` as `(R, R)`-bimodules and such that `[R, R]` contains no nonzero left ideal.
Is `R` a symmetric algebra?

`main` states yes. A disproof is a finite-dimensional algebra over a finite field satisfying
both conditions that is not symmetric.

Formalization. `R` is a `k`-algebra with `FiniteDimensional k R` and `k` is a finite field.
`J` is `Ideal.jacobson ⊥`; for a noncommutative ring `Ideal R` consists of left ideals, and
the intersection of the maximal left ideals is the two-sided Jacobson radical. The left socle
is the sum of the minimal left ideals, i.e. the supremum of the atoms of the lattice of left
ideals. A bimodule isomorphism `R / J ≅ S` is the same as a `k`-linear map `φ : R → R` with
`φ (a * x * b) = a * φ x * b`, kernel `J` and image `S`. The commutator subspace is the
`k`-span of all `a * b - b * a`. Following the paper, `R` is symmetric if `R ≅ R^ = Hom_k(R, k)`
as `(R, R)`-bimodules, where `(a • f • b) r = f (b * r * a)`. The source phrases the second
condition with right ideals; since both conditions force `R` to be Frobenius, where the left
and right socles coincide, that version is this statement for the opposite algebra, and both
are equivalent as statements about all algebras. All types live in `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_289045

def leftSocle (R : Type) [Ring R] : Ideal R :=
  sSup {I : Ideal R | IsAtom I}

def commutatorSpace (k R : Type) [Field k] [Ring R] [Algebra k R] : Submodule k R :=
  Submodule.span k {x | ∃ a b : R, x = a * b - b * a}

def SocleIsoTop (k R : Type) [Field k] [Ring R] [Algebra k R] : Prop :=
  ∃ φ : R →ₗ[k] R, (∀ a x b : R, φ (a * x * b) = a * φ x * b) ∧
    (LinearMap.ker φ : Set R) = (Ideal.jacobson (⊥ : Ideal R) : Set R) ∧
      (LinearMap.range φ : Set R) = (leftSocle R : Set R)

def IsSymmetricAlgebra (k R : Type) [Field k] [Ring R] [Algebra k R] : Prop :=
  ∃ ψ : R ≃ₗ[k] (R →ₗ[k] k), ∀ a x b r : R, ψ (a * x * b) r = ψ x (b * r * a)

theorem main : ∀ (k R : Type) [Field k] [Finite k] [Ring R] [Algebra k R]
    [FiniteDimensional k R], SocleIsoTop k R →
      (∀ I : Ideal R, (I : Set R) ⊆ (commutatorSpace k R : Set R) → I = ⊥) →
        IsSymmetricAlgebra k R := by
  sorry

end OMA.S_mo_289045
