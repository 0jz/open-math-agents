import Mathlib

/-!
# An involution defined on the intersection of opposite Schubert cells in real full flag manifolds

Source: https://mathoverflow.net/questions/426398
Credit: @bufoproover

Let `F_n` be the manifold of complete flags in `ℝⁿ`. The standard opposite flags
`σ₋` and `σ₊` are formed by taking successive spans of the standard basis in
increasing and decreasing order, respectively. For a flag `σ`, let `C(σ)` be
the maximal Schubert cell of flags transverse to `σ`.

Identify `C(σ₋)` with the group `U_n` of upper triangular real matrices with
diagonal entries all equal to one, via `u ↦ u • σ₊`. In these coordinates,
`C(σ₊) ∩ C(σ₋)` consists of the matrices for which the determinant of the
upper-right `k × k` block is nonzero for every `1 ≤ k < n`. With zero-based
indices, this block uses rows `0` through `k - 1` and columns `n - k` through
`n - 1`, both in increasing order. The intersection has the subspace topology
from the Euclidean topology on real matrices.

Inversion `u ↦ u⁻¹` preserves the intersection. Does it preserve any of its
connected components setwise? The source notes that it does not when `n = 3`
or `n ≡ 2 mod 4`, and asks whether this holds in general. The conjecture is
that for every `n ≥ 2` and every matrix `u` in the intersection, `u⁻¹` does
not belong to the connected component of `u` within the intersection. The
dimension convention excludes `n = 1`, where the intersection is a single
point fixed by inversion.
-/

namespace OMA.S_mo_426398

def upperRight {n k : ℕ} (h : k ≤ n) (u : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  u.submatrix (Fin.castLE h)
    (fun j : Fin k => Fin.cast (Nat.sub_add_cancel h) (Fin.natAdd (n - k) j))

def oppositeCellIntersection (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {u | u.BlockTriangular id ∧
    (∀ i : Fin n, u i i = 1) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ hk : k < n, (upperRight (Nat.le_of_lt hk) u).det ≠ 0)}

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ u ∈ oppositeCellIntersection n,
      u⁻¹ ∉ connectedComponentIn (oppositeCellIntersection n) u := by
  sorry

end OMA.S_mo_426398
