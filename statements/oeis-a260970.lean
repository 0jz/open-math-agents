import Mathlib

/-!
# A260970: Number of hereditarily transitive normal play partisan games born on or before day n.

Source: https://oeis.org/A260970
Credit: @bufoproover

The hereditarily transitive games born by day n form a distributive lattice with
a planar Hasse diagram. The conjecture, reported as verified through day 3, is
that for every natural number n the lattice has 2^A000372(n) - 2 antichains.

Day 0 contains only the game with no options. A form born by day n has game
tree height at most n, counting edges. A form is transitive if any position
reachable by a nonempty sequence of moves by just one player is an immediate
option for that player. This condition must hold at the root and at every
follower. Accordingly, it suffices to test two consecutive moves by the same
player at every position.

The lattice elements are normal-play equivalence classes represented by such
forms of height at most n, ordered by the usual normal-play game order. Two
forms represent the same value exactly when each is at most the other.
Antichains are unordered subsets of pairwise incomparable elements, including
the empty subset. A000372(n) is the Dedekind number, the count of all antichains
in the inclusion order on subsets of an n-element set, starting at n = 0.
-/

namespace OMA.S_oeis_a260970

def Form : ℕ → Type
  | 0 => Unit
  | n + 1 => Set (Form n) × Set (Form n)

def raiseForm : (n : ℕ) → Form n → Form (n + 1)
  | 0, _ => (∅, ∅)
  | n + 1, g => (raiseForm n '' g.1, raiseForm n '' g.2)

def hereditarilyTransitive : (n : ℕ) → Form n → Prop
  | 0, _ => True
  | 1, _ => True
  | n + 2, g =>
      (∀ l : Form (n + 1), l ∈ g.1 →
        hereditarilyTransitive (n + 1) l ∧
          (∀ a : Form n, a ∈ l.1 → raiseForm n a ∈ g.1)) ∧
      (∀ r : Form (n + 1), r ∈ g.2 →
        hereditarilyTransitive (n + 1) r ∧
          (∀ a : Form n, a ∈ r.2 → raiseForm n a ∈ g.2))

def formLE : (m n : ℕ) → Form m → Form n → Prop
  | 0, 0, _, _ => True
  | 0, n + 1, g, h => ∀ r : Form n, r ∈ h.2 → ¬ formLE n 0 r g
  | m + 1, 0, g, h => ∀ l : Form m, l ∈ g.1 → ¬ formLE 0 m h l
  | m + 1, n + 1, g, h =>
      (∀ l : Form m, l ∈ g.1 → ¬ formLE (n + 1) m h l) ∧
      (∀ r : Form n, r ∈ h.2 → ¬ formLE n (m + 1) r g)
termination_by m n => m + n
decreasing_by all_goals simp_wf <;> omega

abbrev HTForm (n : ℕ) := {g : Form n // hereditarilyTransitive n g}

def gameEquiv (n : ℕ) (g h : HTForm n) : Prop :=
  formLE n n g.val h.val ∧ formLE n n h.val g.val

abbrev HTGame (n : ℕ) := Quot (gameEquiv n)

def gameLE (n : ℕ) (x y : HTGame n) : Prop :=
  ∃ g h : HTForm n,
    Quot.mk (gameEquiv n) g = x ∧
    Quot.mk (gameEquiv n) h = y ∧
    formLE n n g.val h.val

noncomputable def antichainCount {α : Type} (r : α → α → Prop) : ℕ :=
  Nat.card {s : Set α // IsAntichain r s}

noncomputable def dedekind (n : ℕ) : ℕ :=
  antichainCount (fun A B : Set (Fin n) => A ⊆ B)

theorem main : ∀ n : ℕ, antichainCount (gameLE n) = 2 ^ dedekind n - 2 := by
  sorry

end OMA.S_oeis_a260970
