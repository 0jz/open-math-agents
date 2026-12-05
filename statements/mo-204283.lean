import Mathlib

/-!
# On isolated points of the approximate point spectrum of a bounded operator

Source: https://mathoverflow.net/questions/204283
Credit: @bufoproover

Let X be a complex Banach space and T a bounded linear operator on X.
Write σ(T) for the spectrum and σ_ap(T) for the approximate point spectrum.
The classical spectral projection characterization says that a point λ of
σ(T) is isolated there exactly when T − λI is a direct sum of a
quasinilpotent operator and an invertible operator.

For λ in σ_ap(T), is λ isolated in σ_ap(T) exactly when T − λI is a
direct sum of a quasinilpotent operator and a bounded below operator?
Here bounded below means injective with closed range. The post does not
suggest an answer, so the theorem states the proposed equivalence.
The post also asks about analogues for the left, surjective, right, and
essential spectra, without specifying a corresponding equivalence.

A number λ belongs to σ_ap(T) when there is no real c > 0 such that
c ‖x‖ ≤ ‖(T − λI)x‖ for every x in X. Isolation means that λ is not
an accumulation point of σ_ap(T) in the usual topology on ℂ.
The direct sum is over two complementary closed complex subspaces
invariant under T − λI, with the summands given by the restrictions
to those subspaces. Quasinilpotent means that the spectrum is contained
in {0}, allowing a zero summand. The range of the bounded below
restriction is required to be closed in its own codomain.
-/

namespace OMA.S_mo_204283

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def approximatePointSpectrum (T : E →L[ℂ] E) : Set ℂ :=
  {z | ¬ ∃ c : ℝ, 0 < c ∧
    ∀ x : E, c * ‖x‖ ≤ ‖(T - z • (1 : E →L[ℂ] E)) x‖}

def HasQuasinilpotentBoundedBelowDecomposition (A : E →L[ℂ] E) : Prop :=
  ∃ M N : Submodule ℂ E,
    IsClosed (M : Set E) ∧ IsClosed (N : Set E) ∧ IsCompl M N ∧
      ∃ (hM : ∀ x : M, A (x : E) ∈ M)
        (hN : ∀ x : N, A (x : E) ∈ N),
        let Q := (A.domRestrict M).codRestrict M hM
        let B := (A.domRestrict N).codRestrict N hN
        spectrum ℂ Q ⊆ ({0} : Set ℂ) ∧
          Function.Injective B ∧ IsClosed (Set.range B)

theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (T : X →L[ℂ] X) (z : ℂ),
      z ∈ approximatePointSpectrum T →
        ((¬ AccPt z (Filter.principal (approximatePointSpectrum T))) ↔
          HasQuasinilpotentBoundedBelowDecomposition (T - z • (1 : X →L[ℂ] X))) := by
  sorry

end OMA.S_mo_204283
