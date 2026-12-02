import Mathlib

/-!
# Complex interpolation of a Banach space and its antidual when the space has a basis

Source: https://mathoverflow.net/questions/146314
Credit: @bufoproover

For a complex Banach space `X` and its antidual `X̂*`, complex interpolation can
in some cases make `(X, X̂*)` at parameter `1/2` a Hilbert space. In the setting
of a Schauder basis, the question asks when the following condition, used to
obtain `ℓ₂` at the interpolation midpoint, holds:

(H) The sum `X + X̂*` contains `ℓ₂` as a space of sequences, and the natural
inclusion is continuous.

The question asks in particular about unconditional bases. The statement below
asserts (H) for every Schauder basis, without assuming unconditionality.

The basis is indexed by `ℕ` starting at zero. Its continuous coordinate
functionals are biorthogonal to the basis vectors, and the partial sum over
`0 ≤ n < N` converges in norm to the given vector as `N` tends to infinity.
The sequence of `x : X` consists of its basis coordinates. The antidual is
the space of continuous conjugate-linear functionals with the operator norm
and pointwise scalar multiplication. The sequence of `f : X̂*` has coordinate
`f (b n)` at index `n`.

The sum is the quotient of the product with norm `‖x‖ + ‖f‖` by the kernel
of coordinatewise addition. Thus the sum norm of a sequence is the infimum
of `‖x‖ + ‖f‖` over all its decompositions. Here `ℓ₂` consists of all
square-summable complex sequences on `ℕ`, with its usual norm. A solution
gives a continuous complex-linear map into the sum that preserves every
coordinate of every such sequence. No continuity of an inverse on the
image, or interpolation identity, is required.
-/

namespace OMA.S_mo_146314

abbrev SumDomain (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  WithLp 1 (X × (X →SL[starRingEnd ℂ] ℂ))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

noncomputable def coordinateSum (b : SchauderBasis ℂ X) :
    SumDomain X →ₗ[ℂ] (ℕ → ℂ) where
  toFun z n := b.coord n (WithLp.ofLp z).1 + (WithLp.ofLp z).2 (b n)
  map_add' x y := by
    funext n
    change
      b.coord n ((WithLp.ofLp x).1 + (WithLp.ofLp y).1) +
          ((WithLp.ofLp x).2 (b n) + (WithLp.ofLp y).2 (b n)) =
        (b.coord n (WithLp.ofLp x).1 + (WithLp.ofLp x).2 (b n)) +
          (b.coord n (WithLp.ofLp y).1 + (WithLp.ofLp y).2 (b n))
    rw [map_add]
    abel
  map_smul' c x := by
    funext n
    change
      b.coord n (c • (WithLp.ofLp x).1) + c • ((WithLp.ofLp x).2 (b n)) =
        c • (b.coord n (WithLp.ofLp x).1 + (WithLp.ofLp x).2 (b n))
    rw [map_smul, smul_add]

abbrev CoordinateSumSpace (b : SchauderBasis ℂ X) :=
  SumDomain X ⧸ (coordinateSum b).ker

noncomputable def sumCoordinates (b : SchauderBasis ℂ X) :
    CoordinateSumSpace b →ₗ[ℂ] (ℕ → ℂ) :=
  (coordinateSum b).ker.liftQ (coordinateSum b) le_rfl

theorem main : ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (b : SchauderBasis ℂ X),
    ∃ ι : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] CoordinateSumSpace b,
      ∀ (a : lp (fun _ : ℕ => ℂ) 2) (n : ℕ), sumCoordinates b (ι a) n = a n := by
  sorry

end OMA.S_mo_146314
