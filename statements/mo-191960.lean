import Mathlib

/-!
# Effects of merging states on the limiting distribution of a Markov Chain

Source: https://mathoverflow.net/questions/191960
Credit: @bufoproover

Consider a discrete-time homogeneous Markov chain on `Fin n`, with a stochastic
matrix `M` and a vector `w` of nonnegative integer costs. We index states from
zero and use the row-stochastic convention: `M i j` is the probability of
moving from `i` to `j`. Fix an arbitrary initial state `a` at time zero.
The cost of the chain is the dot product of `w` with the limiting distribution
from `a`. This limit is stationary, but an arbitrary stationary distribution
is not used in its place.

For distinct states `q` and `s`, form `M_q` by deleting `q` and redirecting
every transition into `q` from a surviving state to `s`. Thus the columns for
`q` and `s` are summed and the row for `q` is discarded. Form `M_s` by
interchanging `q` and `s`. Each surviving state keeps its original cost.
In each merge the initial state is the image of `a`, so if `a` was deleted,
the merged chain starts at the state into which it was merged.

The claim is that, whenever the three ordinary time-marginal limits exist
from these initial states, at least one of `M_q` and `M_s` has cost no greater
than that of `M`. The source singles out the case of two transient states
with at least one reachable from the other, while also asking for the
general claim.
-/

namespace OMA.S_mo_191960

open Filter
open scoped BigOperators Topology

def mergeState {α : Type*} [DecidableEq α] {q s : α} (h : q ≠ s)
    (i : α) : {j : α // j ≠ q} :=
  if hi : i = q then ⟨s, Ne.symm h⟩ else ⟨i, hi⟩

noncomputable def mergeMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) {q s : α} (h : q ≠ s) :
    Matrix {i : α // i ≠ q} {i : α // i ≠ q} ℝ :=
  Matrix.of fun i j => ∑ k : α, if mergeState h k = j then M i.val k else 0

def IsLimitFrom {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (a : α) (π : α → ℝ) : Prop :=
  Tendsto (fun t : ℕ => fun i : α => (M ^ t) a i) atTop (𝓝 π)

theorem main :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
      (hM : M ∈ Matrix.rowStochastic ℝ (Fin n))
      (w : Fin n → ℕ) (q s a : Fin n) (hqs : q ≠ s)
      (π : Fin n → ℝ)
      (πq : {i : Fin n // i ≠ q} → ℝ)
      (πs : {i : Fin n // i ≠ s} → ℝ)
      (hπ : IsLimitFrom M a π)
      (hπq : IsLimitFrom (mergeMatrix M hqs) (mergeState hqs a) πq)
      (hπs : IsLimitFrom (mergeMatrix M (Ne.symm hqs)) (mergeState (Ne.symm hqs) a) πs),
      dotProduct πq (fun i => (w i.val : ℝ)) ≤ dotProduct π (fun i => (w i : ℝ)) ∨
      dotProduct πs (fun i => (w i.val : ℝ)) ≤ dotProduct π (fun i => (w i : ℝ)) := by
  sorry

end OMA.S_mo_191960
