import Mathlib

/-!
# What is the sequence that maximizes this distance?

Source: https://mathoverflow.net/questions/117370
Credit: @bufoproover

Given `n ≥ 1` segments in the Euclidean plane of lengths `1, …, n`, and
`n - 1` positive angles in radians whose sum is at most `π / 2`, permute
the lengths and angles independently. Place the first segment anywhere,
attach the second at either endpoint of the first, and attach each later
segment at the free endpoint of its predecessor. Which orderings of the
lengths and angles maximize the distance between the start and end of the
chain?

As in the revised diagram in the source discussion, the prescribed angle
at a joint is the clockwise angle from the ray pointing back along the
preceding segment to the ray pointing forward along the next segment.
Thus the change of travel heading has magnitude `π - α`, not `α`.
Headings are measured counterclockwise from the first travel direction.
Indices are zero-based: length label `i` has length `i.val + 1`, and angle
slot `k` is immediately after segment slot `k`. The heading in slot `i`
is `i.val * π` minus the sum of the preceding joint angles, with only the
parity of `i.val` needed in the first term. Angles are permuted by label
and need not be distinct. For `n = 1` there are no joint angles.

The rule for finding maximizers tests each angle ordering but does not
enumerate length orderings. For those headings, cut `[-π, π]` at its
endpoints and at the pairwise heading averages and their shifts by `±π`
that lie in the interval. Sample the cuts and the midpoints between
consecutive cuts. For each sampled direction, assign longer lengths to
larger cosine projections, giving the earlier segment slot the shorter
length in a tie. Compare the squared endpoint distances of the resulting
chains. A pair of orderings is a solution exactly when its squared distance
equals the greatest score from this rule, so all maximizing ties count.
-/

namespace OMA.S_mo_117370

open scoped BigOperators

noncomputable def heading {n : ℕ} (α : Fin (n - 1) → ℝ)
    (τ : Equiv.Perm (Fin (n - 1))) (i : Fin n) : ℝ :=
  (if i.val % 2 = 0 then 0 else Real.pi) -
    (∑ k : Fin (n - 1), if k.val < i.val then α (τ k) else 0)

noncomputable def endpointDistSq {n : ℕ} (θ w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, w i * w j * Real.cos (θ i - θ j)

noncomputable def orderingScore {n : ℕ} (α : Fin (n - 1) → ℝ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))) : ℝ :=
  endpointDistSq (heading (n := n) α τ) (fun i => ((σ i).val : ℝ) + 1)

noncomputable def sampleDirections {n : ℕ} (θ : Fin n → ℝ) : Finset ℝ := by
  classical
  let means : Finset ℝ := (Finset.univ : Finset (Fin n × Fin n)).image
    (fun ij => (θ ij.1 + θ ij.2) / 2)
  let cuts : Finset ℝ :=
    ({-Real.pi, Real.pi} ∪ means ∪ means.image (fun m => m - Real.pi) ∪
      means.image (fun m => m + Real.pi)).filter
      (fun t => -Real.pi ≤ t ∧ t ≤ Real.pi)
  let gaps := (cuts.product cuts).filter
    (fun ab => ab.1 < ab.2 ∧ (∀ c ∈ cuts, ¬ (ab.1 < c ∧ c < ab.2)))
  exact cuts ∪ gaps.image (fun ab => (ab.1 + ab.2) / 2)

noncomputable def rankedLengths {n : ℕ} (θ : Fin n → ℝ) (t : ℝ)
    (i : Fin n) : ℝ := by
  classical
  let p : Fin n → ℝ := fun j => Real.cos (θ j - t)
  let shorter := (Finset.univ : Finset (Fin n)).filter
    (fun j => p j < p i ∨ (p j = p i ∧ j < i))
  exact (shorter.card : ℝ) + 1

noncomputable def candidateScores {n : ℕ} (α : Fin (n - 1) → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).biUnion fun τ =>
    let θ := heading (n := n) α τ
    (sampleDirections θ).image (fun t => endpointDistSq θ (rankedLengths θ t))

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (α : Fin (n - 1) → ℝ),
        (∀ k, 0 < α k) →
        (∑ k : Fin (n - 1), α k) ≤ Real.pi / 2 →
        ∀ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))),
          (∀ (σ' : Equiv.Perm (Fin n)) (τ' : Equiv.Perm (Fin (n - 1))),
            orderingScore α σ' τ' ≤ orderingScore α σ τ) ↔
          IsGreatest (↑(candidateScores (n := n) α) : Set ℝ)
            (orderingScore α σ τ) := by
  sorry

end OMA.S_mo_117370
