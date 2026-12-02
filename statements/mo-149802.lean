import Mathlib

/-!
# The Kleene theorem

Source: https://mathoverflow.net/questions/149802
Credit: @bufoproover

The Myhill–Nerode theorem characterizes languages accepted by finite automata
as unions of classes of finite-index congruences. The Kleene theorem
characterizes those same languages as regular. The question asks for a direct
proof, without using automata, that a language is a union of classes of a
finite-index congruence if and only if it is regular.

The alphabet is finite, and words include the empty word. A congruence is a
monoid congruence on words under concatenation. It has finite index when its
quotient is finite, and the language is a union of its classes when any two
congruent words have the same membership in the language. A language is
regular when it is denoted by a regular expression built from the empty
language, the empty word, and individual letters using union, concatenation,
and Kleene star. A solution is a proof of both directions without automata.
-/

namespace OMA.S_mo_149802

theorem main : ∀ (α : Type*) [Finite α] (L : Language α),
    (∃ c : Con (FreeMonoid α), Finite c.Quotient ∧
      ∀ x y : FreeMonoid α, c x y → (x.toList ∈ L ↔ y.toList ∈ L)) ↔
    (∃ r : RegularExpression α, r.matches' = L) := by
  sorry

end OMA.S_mo_149802
