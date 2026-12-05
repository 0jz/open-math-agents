import Mathlib

/-!
# Is the limit of classical Laver tables connected anywhere?

Source: https://mathoverflow.net/questions/260524
Credit: @bufoproover

For each natural number n, the nth classical Laver table is the unique
operation ∗ₙ on {1, …, 2^n} satisfying
x ∗ₙ (y ∗ₙ z) = (x ∗ₙ y) ∗ₙ (x ∗ₙ z) for all x, y, z, and
x ∗ₙ 1 = x + 1 modulo 2^n for all x. The residue zero is represented
by the label 2^n. In Lean, the label x is stored as x − 1 in Fin (2^n).

Let Lₙ reverse exactly n binary digits on {0, …, 2^n − 1}, including
leading zeros. The digit at position k, counted from zero at the least
significant end, moves to position n − 1 − k. At n = 0 this reverses
the empty string. On table labels set Lₙ♯(x) = Lₙ(x − 1) + 1 and
x ♯ₙ y = Lₙ♯(Lₙ♯(x) ∗ₙ Lₙ♯(y)).

Let Cₙ be the set of points (x / 2^n, (x ♯ₙ y) / 2^n) as x and y
range independently over {1, …, 2^n}. Let C be the limit of Cₙ as n
tends to infinity in the Hausdorff hyperspace of the closed unit square.
The plots and their limit are nonempty, so the formalization uses the
Hausdorff metric on nonempty compact subsets of the square.

Does C contain a nonempty relatively open connected subset? A nonempty
relatively open path-connected subset? Does a connected component or a
path component have nonempty relative interior? Is any connected
component or path component a singleton? In all six questions, openness,
interior, and components are taken in C with its subspace topology.
A singleton component must consist of exactly one point.

The author suspects a negative answer to each question. The statement
records the unique tables and their Hausdorff limit and asserts all six
negative answers. The suggestion that large cardinal hypotheses may be
needed for a proof is not a hypothesis of the questions.
-/

namespace OMA.S_mo_260524

open Filter TopologicalSpace
open scoped Topology

abbrev TableIndex (n : ℕ) := Fin (2 ^ n)

def HasLaverSuccessor {n : ℕ} (A : Shelf (TableIndex n)) : Prop :=
  ∀ x : TableIndex n,
    (@Shelf.act _ A x ⟨0, by positivity⟩).val = (x.val + 1) % (2 ^ n)

def reverseBits {n : ℕ} (x : TableIndex n) : TableIndex n :=
  (BitVec.ofFin x : BitVec n).reverse.toFin

def reorderedOp {n : ℕ} (A : Shelf (TableIndex n)) (x y : TableIndex n) :
    TableIndex n :=
  reverseBits (n := n)
    (@Shelf.act _ A (reverseBits (n := n) x) (reverseBits (n := n) y))

abbrev Square := ↥unitInterval × ↥unitInterval

noncomputable def plotCoord {n : ℕ} (x : TableIndex n) : ↥unitInterval :=
  ⟨((x.val + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).2
      rw [one_mul]
      exact_mod_cast (Nat.succ_le_of_lt x.isLt)⟩

noncomputable def plot {n : ℕ} (A : Shelf (TableIndex n)) :
    NonemptyCompacts Square :=
  let f : TableIndex n × TableIndex n → Square :=
    fun p => (plotCoord (n := n) p.1, plotCoord (n := n) (reorderedOp (n := n) A p.1 p.2))
  let z : TableIndex n := ⟨0, by positivity⟩
  ⟨⟨Set.range f, (Set.finite_range f).isCompact⟩,
    ⟨f (z, z), ⟨(z, z), rfl⟩⟩⟩

theorem main :
    ∃ A : (n : ℕ) → Shelf (TableIndex n),
      (∀ n, HasLaverSuccessor (n := n) (A n) ∧
        ∀ B : Shelf (TableIndex n), HasLaverSuccessor (n := n) B → B = A n) ∧
      ∃ C : NonemptyCompacts Square,
        Tendsto (fun n => plot (n := n) (A n)) atTop (𝓝 C) ∧
        (let X := ↥(C : Set Square)
         (¬ ∃ U : Set X, IsOpen U ∧ IsConnected U) ∧
         (¬ ∃ U : Set X, IsOpen U ∧ IsPathConnected U) ∧
         (¬ ∃ x : X, (interior (connectedComponent x)).Nonempty) ∧
         (¬ ∃ x : X, (interior (pathComponent x)).Nonempty) ∧
         (¬ ∃ x : X, connectedComponent x = {x}) ∧
         (¬ ∃ x : X, pathComponent x = {x})) := by
  sorry

end OMA.S_mo_260524
