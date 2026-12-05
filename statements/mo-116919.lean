import Mathlib

/-!
# Existence of a Frobenius endomorphism of ramified extensions with unperfect residual field

Source: https://mathoverflow.net/questions/116919
Credit: @bufoproover

Let p be prime and let K be a complete valued extension of ℚ_p, with residue
field k not necessarily perfect. Suppose σ is a ring endomorphism of K lifting
the p-th power map on k. For an arbitrary finite extension L/K, must there be
a finite extension M/L with a Frobenius endomorphism extending σ or a positive
power of σ? The post discusses the cases where K/ℚ_p is finite or L/K is
unramified and asks about the ramified case. The statement below is the
affirmative form of the question, with L/K still arbitrary.

The valuation on K is rank one, written multiplicatively with nonnegative
real values and normalized to restrict to the usual p-adic norm. Completeness
is for the topology of this valuation. The finite extension M/L is represented
inside an algebraic closure of L, and its valuation restricts to that of K
through the tower K → L → M. The choice M = L is allowed.

A solution is a unital ring endomorphism τ of M and a positive integer r such
that τ restricts to the r-fold iterate of σ on K and induces the p^r-th power
map on the residue field of M. Here r = 1 covers σ itself, and r = 0 is not
allowed. Lifting a residue power means preserving the valuation ring and
commuting with reduction followed by that power map.
-/

namespace OMA.S_mo_116919

def LiftsResiduePower {F : Type*} [Field F] (A : ValuationSubring F)
    (q : ℕ) (f : F →+* F) : Prop :=
  ∃ f₀ : ↥A →+* ↥A, ∀ x : ↥A,
    (f₀ x : F) = f (x : F) ∧
      IsLocalRing.residue (↥A) (f₀ x) = (IsLocalRing.residue (↥A) x) ^ q

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K] [Algebra (Padic p) K]
      (v : Valuation K NNReal),
      CompleteSpace (WithVal v) →
      (∀ x : Padic p, v (algebraMap (Padic p) K x) = ‖x‖₊) →
      ∀ (σ : K →+* K), LiftsResiduePower v.valuationSubring p σ →
      ∀ (L : Type*) [Field L] [Algebra K L], Module.Finite K L →
        ∃ M : IntermediateField L (AlgebraicClosure L),
          Module.Finite L ↥M ∧
            ∃ (w : Valuation ↥M NNReal) (r : ℕ) (τ : ↥M →+* ↥M),
              let i : K →+* ↥M := (algebraMap L ↥M).comp (algebraMap K L)
              (∀ x : K, w (i x) = v x) ∧
                0 < r ∧
                LiftsResiduePower w.valuationSubring (p ^ r) τ ∧
                (∀ x : K, τ (i x) = i (Nat.iterate (fun y : K => σ y) r x)) := by
  sorry

end OMA.S_mo_116919
