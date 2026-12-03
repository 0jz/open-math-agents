import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Integrals in Hopf algebras

Source: https://mathoverflow.net/questions/147302

Let `H` be a Hopf algebra over an arbitrary field `K`. A group-like element in the dual
is a unital multiplicative linear functional, represented by `g : H →ₐ[K] K`. Such a
functional belongs to the finite dual even in infinite dimension, since its kernel
is an ideal of codimension one. The set `leftEigenspace g` is the author's `L_g`, and
a nonzero value in `g(L_g)` is a witness `x ∈ leftEigenspace g` with `g x ≠ 0`.
The answer is that no such witness exists for a nonsemisimple `H`.
There is no finite-dimensionality assumption.
-/

namespace OMA.S_mo_147302

/-- The elements on which left multiplication acts through the character `g`. -/
def leftEigenspace {K H : Type*} [Field K] [Ring H] [Algebra K H]
    (g : H →ₐ[K] K) : Set H :=
  {x | ∀ h : H, h * x = g h • x}

/-- The dual character vanishes on its left eigenspace when `H` is not semisimple. -/
theorem main :
    ∀ (K H : Type*) [Field K] [Ring H] [HopfAlgebra K H],
      ¬ IsSemisimpleRing H → ¬ ∃ (g : H →ₐ[K] K) (x : H), x ∈ leftEigenspace g ∧ g x ≠ 0 := by
  sorry

end OMA.S_mo_147302
