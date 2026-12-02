import Mathlib

/-!
# Is there a notion analogous to separability but requiring definable rather than countable sets?

Source: https://mathoverflow.net/questions/191385
Credit: @bufoproover

In the Böhm tree model of the λ-calculus, every element is a directed
supremum of definable elements. Other models, such as `D∞` and `P(ω)`,
have extra elements, such as step functions, that are not suprema of sets
of λ-definable elements. Likewise, every standard real is a supremum of
rational points, which are definable using 0, 1, addition, subtraction,
multiplication, and division. Nonstandard models can have extra elements
such as infinitesimals.

For a given notion of definability, is there a common name for the property
that every element of a model is the supremum of a set of definable elements?
The source compares this property with separability of metric spaces,
algebraicity of continuous lattices, completeness of partial orders or
semilattices, standardness of models of the reals, and full abstraction of
programming language models.

The order-theoretic term is join-density of the set of definable elements.
The model is represented by its underlying partial order `α`, and the chosen
notion of definability by a fixed set `D : Set α`. For each `x : α`, a
witness is any subset of `D` whose least upper bound in `α` is `x`.
The witness need not be definable, countable, nonempty, or directed.
No completeness is assumed. The theorem identifies this property with
the condition that each `x` is the least upper bound of all definable
elements at or below it.
-/

namespace OMA.S_mo_191385

def JoinDense {α : Type*} [PartialOrder α] (D : Set α) : Prop :=
  ∀ x : α, IsLUB {d : α | d ∈ D ∧ d ≤ x} x

variable {α : Type*} [PartialOrder α] (D : Set α)

theorem main : (∀ x : α, ∃ S : Set α, S ⊆ D ∧ IsLUB S x) ↔ JoinDense D := by
  sorry

end OMA.S_mo_191385
