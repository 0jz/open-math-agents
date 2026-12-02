import Mathlib

/-!
# Algebraic conditions of separability

Source: https://mathoverflow.net/questions/130149
Credit: @bufoproover

Let X be a real vector space with no norm or topology assumed, and let Y be
a convex subset of X with 0 ∉ Y. Under what algebraic conditions does there
exist a hyperplane L through 0 such that Y lies in one of the closed
halfspaces bounded by L?

The usual Hahn–Banach separation argument assumes that Y has nonempty
algebraic interior: there is a point p ∈ Y such that for each x ∈ X there
is an ε > 0 with p + t • (x − p) ∈ Y whenever 0 < t < ε. The question asks
for a condition that does not require this and that covers, in particular,
the cone of nonnegative functions in real Lᵖ translated by any nonzero
nonnegative function.

The criterion stated here is that there exists a convex absorbent set U
such that C + U is not all of X, where C is the conic hull of Y and addition
is pointwise. The conic hull includes 0, even when Y is empty, and consists
of all finite nonnegative linear combinations of elements of Y. Absorbent
means that every x ∈ X lies in a • U for every real scalar a of sufficiently
large absolute value. In the Lᵖ example, for 1 ≤ p ≤ ∞, nonnegativity is
understood almost everywhere. If g is the translating function, C lies in
the norm-closed nonnegative cone, which excludes −g. Thus a sufficiently
small norm ball about 0 serves as U for that example.

A separator is represented by a nonzero real linear functional f, with
L = ker f. Its sign is chosen so that f is nonnegative on Y. Points of Y
may lie on L; no strict inequality or continuity of f is required.
-/

namespace OMA.S_mo_130149

open scoped Pointwise

theorem main :
    ∀ (X : Type*) [AddCommGroup X] [Module ℝ X] (Y : Set X),
      Convex ℝ Y → (0 : X) ∉ Y →
        ((∃ U : Set X, Convex ℝ U ∧ Absorbent ℝ U ∧
            (↑(PointedCone.hull ℝ Y) : Set X) + U ≠ Set.univ) ↔
          (∃ f : X →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ Y, 0 ≤ f y)) := by
  sorry

end OMA.S_mo_130149
