import Mathlib

/-!
# Interpretation of Hilbert/Frobenius series shift

Source: https://mathoverflow.net/questions/294644
Credit: @bufoproover

A graded vector space V has Hilbert series ∑ᵢ qⁱ dim Vⁱ. For a graded
complex Sₙ-representation M, the coefficient of qⁱ in its Frobenius series
Φ(x;q) is ∑λ mult(S^λ,Mⁱ) s_λ(x), where λ ranges over the partitions of n
and s_λ is the corresponding Schur function. Can one construct a graded
Sₙ-representation with Frobenius series Φ(x;q+1)?

The input and output have finite-dimensional pieces in all natural-number
degrees, including zero, and Sₙ is the permutation group of `Fin n`.
To compare Schur coefficients, test every simple representation S; its
multiplicity in a piece is the complex dimension of the space of equivariant
maps from S to that piece. For the ordinary formal shift, substitute q+1
into the truncations in degrees 0 ≤ i < c and require every coefficient
to stabilize as c increases. No support restriction is imposed on the
input: the statement identifies exactly when the shift is defined. On
that domain, a basis-independent realization takes in degree j one copy
of Mⁱ for each j-element subset of `Fin i`, with Sₙ acting on Mⁱ and
fixing the labels. Any cutoff beyond the nonzero pieces can be used.
The construction uses the finite product in the representation category,
which is also a direct sum.

The separate monomial-lifting sub-question starts with an invariant span
of k homogeneous degree-d polynomials in n complex variables. Write
each monomial with its factor indices in nondecreasing order, with
repetitions, and choose a subset A of the d positions. Replace the factors
in those positions by y-variables with the same indices, using the same
A for every term and generator, then return to commuting variables.
Indices and positions start at zero. The proposed copies are separately
labelled by A, have degree d − |A| counting x-factors, and are meant to
carry the original action via the lift, with Sₙ permuting x and y indices
simultaneously. The statement gives a negative answer to this construction
in general, separately from the affirmative realization on the domain of
the shift.
-/

namespace OMA.S_mo_294644

open CategoryTheory

abbrev SymmetricRep (n : ℕ) := FDRep ℂ (Equiv.Perm (Fin n))

abbrev GradedRep (n : ℕ) := ℕ → SymmetricRep n

noncomputable def shiftedTruncation {n : ℕ}
    (M : GradedRep n) (S : SymmetricRep n) (c : ℕ) : Polynomial ℕ :=
  Polynomial.comp
    ((Finset.range c).sum fun i =>
      Polynomial.monomial i (Module.finrank ℂ (S ⟶ M i)))
    (Polynomial.X + 1)

def HasShiftCoefficient {n : ℕ}
    (M : GradedRep n) (S : SymmetricRep n) (j a : ℕ) : Prop :=
  ∃ b : ℕ, ∀ c : ℕ, b ≤ c → (shiftedTruncation M S c).coeff j = a

def ShiftDefined {n : ℕ} (M : GradedRep n) : Prop :=
  ∀ (S : SymmetricRep n), Simple S →
    ∀ j : ℕ, ∃ a : ℕ, HasShiftCoefficient M S j a

def IsSupportBound {n : ℕ} (M : GradedRep n) (b : ℕ) : Prop :=
  ∀ i : ℕ, b ≤ i → Module.finrank ℂ (M i) = 0

noncomputable def shiftedRep {n : ℕ} (M : GradedRep n) (b : ℕ) :
    GradedRep n :=
  fun j => Limits.limit (Discrete.functor
    (fun a : (Σ i : Fin b, {A : Finset (Fin i.val) // A.card = j}) =>
      M a.1.val))

noncomputable def positionLift {n : ℕ} (A : Finset ℕ)
    (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  p.support.sum fun e =>
    let factors := (List.finRange n).flatMap fun a => List.replicate (e a) a
    MvPolynomial.C (MvPolynomial.coeff e p) *
      (factors.mapIdx fun t a =>
        MvPolynomial.X (if t ∈ A then Sum.inr a else Sum.inl a)).prod

def MonomialLiftingWorks : Prop :=
  ∀ (n d k : ℕ) (m : Fin k → MvPolynomial (Fin n) ℂ),
    (∀ a, (m a).IsHomogeneous d) →
    let V := Submodule.span ℂ (Set.range m)
    (∀ (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) ℂ), p ∈ V →
      MvPolynomial.rename (fun a => σ a) p ∈ V) →
    ∀ A : Finset ℕ, A ⊆ Finset.range d →
      (∀ p ∈ V, ∀ r ∈ V, positionLift A p = positionLift A r → p = r) ∧
      (∀ p ∈ V,
        MvPolynomial.IsWeightedHomogeneous
          (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0))
          (positionLift A p) (d - A.card) ∧
        ∀ σ : Equiv.Perm (Fin n),
          MvPolynomial.rename (Sum.map (fun a => σ a) (fun a => σ a))
              (positionLift A p) =
            positionLift A (MvPolynomial.rename (fun a => σ a) p))

theorem main :
    (∀ (n : ℕ) (M : GradedRep n),
      ShiftDefined M ↔ ∃ b : ℕ, IsSupportBound M b) ∧
    (∀ (n : ℕ) (M : GradedRep n) (b : ℕ), IsSupportBound M b →
      ∀ (S : SymmetricRep n), Simple S →
        ∀ j : ℕ,
          HasShiftCoefficient M S j
            (Module.finrank ℂ (S ⟶ shiftedRep M b j))) ∧
    ¬ MonomialLiftingWorks := by
  sorry

end OMA.S_mo_294644
