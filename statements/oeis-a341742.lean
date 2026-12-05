import Mathlib

/-!
# A341742: Nodes of a binary tree read by depth

Source: https://oeis.org/A341742
Credit: @bufoproover

The root is labeled 1 and has depth zero. Every node labeled N has right
child 2 * N. If N is even, its left child is N + 1 when N + 1 is not
prime, and otherwise it has no left child. If N is odd, it has a left
child exactly when N + 2 is the square of a prime, and that prime is
the left child. The sequence starts at index 1 and lists the nodes by
increasing depth, from left to right within each depth. ([leanprover-community.github.io](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Function/Iterate.html))

The map f from A340801 sends an even n to n / 2, an odd prime n to
n ^ 2 - 2, and every other n to n - 1. We take f on the natural
numbers, so f sends 1 to 0 and 0 to 0. Iteration starts at index zero,
with the starting value itself. Conjecture 1 is read as saying that for
every starting value n > 1, distinct indices have distinct values up
to and including the first visit to 1, or at all indices if there is
no such visit. Conjecture 2 says that every positive starting value
reaches 1, allowing zero steps for the starting value 1. ([oeis.org](https://oeis.org/A340801/internal))

If both conjectures hold, every positive integer occurs exactly once
in A341742. An occurrence is a finite valid path from the root:
false means left, true means right, and a path that requests a missing
child does not count. The empty path represents the root. ([oeis.org](https://oeis.org/A341742))
-/

namespace OMA.S_oeis_a341742

def orbitMap (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else if Nat.Prime n then n ^ 2 - 2
  else n - 1

def child : Bool → ℕ → Option ℕ
  | true, n => some (2 * n)
  | false, n =>
      if n % 2 = 0 then
        if Nat.Prime (n + 1) then none else some (n + 1)
      else
        let p := Nat.sqrt (n + 2)
        if p ^ 2 = n + 2 ∧ Nat.Prime p then some p else none

def pathEnd (path : List Bool) : Option ℕ :=
  path.foldl (fun label direction => label.bind (child direction)) (some 1)

theorem main :
    (∀ n : ℕ, 1 < n →
      Set.InjOn (fun i : ℕ => Nat.iterate orbitMap i n)
        {i : ℕ | ∀ j : ℕ, j < i → Nat.iterate orbitMap j n ≠ 1}) →
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, Nat.iterate orbitMap k n = 1) →
    ∀ n : ℕ, 0 < n → ∃! path : List Bool, pathEnd path = some n := by
  sorry

end OMA.S_oeis_a341742
