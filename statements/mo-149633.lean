import Mathlib

/-!
# Using topological pressure to determine a subshift of finite type

Source: https://mathoverflow.net/questions/149633
Credit: @bufoproover

A hidden irreducible n × n zero-one matrix A is chosen, and its size n is
announced. The full shift Σ consists of one-sided sequences on the alphabet
{1, …, n}. The subshift Σ_A consists of the sequences whose consecutive
symbols i, j satisfy Aᵢⱼ = 1. Irreducibility means that every ordered pair
of symbols is joined by a directed walk of positive length, including when
the two symbols coincide.

At each query, choose a function f : Σ → ℝ and receive the exact value
of the topological pressure of its restriction to Σ_A for the left shift
on Σ_A. The source observes that n² queries suffice using the indicators
of each possible pair of first and second symbols. Can one do better?
In particular, is there a constant number k, independent of n, of queries
that always suffices when the functions must be locally constant? The
source also mentions the more general game without that restriction.

Here n is any positive integer. Lean uses `Fin n` for the symbol labels
and starts sequence coordinates at zero. Local constancy is for the
product topology of the discrete alphabet. Pressure is expressed as the
limsup of the logarithm of the length-m cylinder partition sum divided
by m: each cylinder contributes the supremum of the exponential of the
m-term orbit sum over its points in Σ_A, or zero if it has no such points.
Queries may depend on the earlier replies. A strategy succeeds if its
reply transcript uniquely determines the labeled matrix, not merely
its isomorphism class. A strategy that finishes early can be padded to k queries.
-/

namespace OMA.S_mo_149633

abbrev FullShift (n : ℕ) := ℕ → Fin n

abbrev Candidate (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) ℤ //
    Matrix.IsIrreducible A ∧ ∀ i j, A i j = 0 ∨ A i j = 1}

def shift {n : ℕ} (x : FullShift n) : FullShift n :=
  fun t => x (t + 1)

def shiftSpace {n : ℕ} (A : Candidate n) : Set (FullShift n) :=
  {x | ∀ t : ℕ, A.val (x t) (x (t + 1)) = 1}

noncomputable def partitionSum {n : ℕ} (A : Candidate n)
    (f : FullShift n → ℝ) (m : ℕ) : ℝ :=
  Finset.univ.sum fun w : Fin m → Fin n =>
    sSup (insert (0 : ℝ) (Set.image
      (fun x : FullShift n => Real.exp (birkhoffSum (shift (n := n)) f m x))
      {x | x ∈ shiftSpace A ∧ ∀ i : Fin m, x i.val = w i}))

noncomputable def pressure {n : ℕ} (A : Candidate n) (f : FullShift n → ℝ) : ℝ :=
  Filter.limsup
    (fun m : ℕ => Real.log (partitionSum A f (m + 1)) / ((m : ℝ) + 1))
    Filter.atTop

theorem main :
    ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      ∃ (query : (i : Fin k) → (Fin i.val → ℝ) → LocallyConstant (FullShift n) ℝ)
        (replies : Candidate n → Fin k → ℝ),
        (∀ (A : Candidate n) (i : Fin k),
          replies A i = pressure A (fun x =>
            query i (fun j => replies A ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) x)) ∧
        Function.Injective replies := by
  sorry

end OMA.S_mo_149633
