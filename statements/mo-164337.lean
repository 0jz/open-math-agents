import Mathlib

/-!
# How many facets can $\{\|D^T x\|_1\leq 1\}$ have?

Source: https://mathoverflow.net/questions/164337
Credit: @bufoproover

Let n and p be positive integers with n ≤ p, and let D be a real n-by-p
matrix of rank n. How many facets can the polytope
P(D) = {x ∈ ℝⁿ : ‖Dᵀx‖₁ ≤ 1} have? The identity matrix gives 2^n facets.
The question asks how the maximum scales with p and, in particular, whether
2p is best possible in dimension two.

For a fixed D, for which numbers r of columns is there a real n-by-r matrix
B such that ‖Dᵀx‖₁ = ‖Bᵀx‖∞ for every x ∈ ℝⁿ? The least such r is half
the number of facets. The source also asks about the number of vertices.

An index of size m ranges from 0 through m − 1. The 1-norm is the sum of
absolute coordinate values and the infinity norm is their maximum, taken
as zero when r = 0. The column count r ranges over the natural numbers,
and B has no restrictions other than the stated equality. A facet is a
nonempty intersection with a supporting hyperplane of affine dimension
n − 1, where the dimension refers to the intersection itself. Facets are
counted as distinct subsets of P(D); vertices are its extreme points.

The sharp maxima over full-rank D are twice the sum of choose(p − 1, k)
over 0 ≤ k < n for facets and 2 choose(p, n − 1) for vertices. Each maximum
is an upper bound for every admissible D and is attained by an admissible D.
For each fixed D, a matrix B exists exactly when r is at least half the
facet count.
-/

namespace OMA.S_mo_164337

noncomputable def oneNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  letI : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
  ‖(WithLp.toLp 1 v : PiLp 1 (fun _ : Fin m => ℝ))‖

def unitPolytope {n p : ℕ} (D : Matrix (Fin n) (Fin p) ℝ) :
    Set (Fin n → ℝ) :=
  {x | oneNorm (D.transpose.mulVec x) ≤ 1}

def facets {n : ℕ} (P : Set (Fin n → ℝ)) :
    Set (Set (Fin n → ℝ)) :=
  {F | F.Nonempty ∧
    Module.finrank ℝ ↥((affineSpan ℝ F).direction) = n - 1 ∧
    ∃ (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      l ≠ 0 ∧ (∀ x ∈ P, l x ≤ c) ∧
        F = {x | x ∈ P ∧ l x = c}}

theorem main :
    ∀ (n p : ℕ), 0 < n → n ≤ p →
      let facetMax : ℕ := 2 * (Finset.range n).sum (fun k => Nat.choose (p - 1) k)
      let vertexMax : ℕ := 2 * Nat.choose p (n - 1)
      let facetCount := fun D : Matrix (Fin n) (Fin p) ℝ =>
        (facets (unitPolytope D)).encard
      let vertexCount := fun D : Matrix (Fin n) (Fin p) ℝ =>
        (Set.extremePoints ℝ (unitPolytope D)).encard
      (∀ D : Matrix (Fin n) (Fin p) ℝ, D.rank = n →
        facetCount D ≤ (facetMax : ENat) ∧
        vertexCount D ≤ (vertexMax : ENat) ∧
        ∃ r₀ : ℕ, facetCount D = ((2 * r₀ : ℕ) : ENat) ∧
          ∀ r : ℕ,
            (∃ B : Matrix (Fin n) (Fin r) ℝ, ∀ x : Fin n → ℝ,
              oneNorm (D.transpose.mulVec x) = ‖B.transpose.mulVec x‖) ↔
            r₀ ≤ r) ∧
      (∃ D : Matrix (Fin n) (Fin p) ℝ,
        D.rank = n ∧ facetCount D = (facetMax : ENat)) ∧
      (∃ D : Matrix (Fin n) (Fin p) ℝ,
        D.rank = n ∧ vertexCount D = (vertexMax : ENat)) := by
  sorry

end OMA.S_mo_164337
