import Mathlib

/-!
# Non-jumping Turán densities of hypergraphs

Source: https://arxiv.org/abs/2112.14943
Credit: @bufoproover

Is `r! / r^r` a jump for every integer `r ≥ 3`? The statement takes the
affirmative form: for each such `r`, there must be a real `c > 0` such that
no Turán density lies in the open interval `(r! / r^r, r! / r^r + c)`.
In general, a jump for `r ≥ 2` is a real number `α ∈ [0, 1)` with such
an interval `(α, α + c)`.

An `r`-uniform hypergraph on `n` vertices is a finset of `r`-element
subsets of `Fin n`, with vertices indexed from `0` through `n - 1`.
A copy is given by an injective map on all vertices that carries every
edge to an edge; it need not preserve nonedges. A forbidden family is
an arbitrary set of finite `r`-uniform hypergraphs, with no finiteness
restriction on the family itself.

The Turán density of a family is the limit as `n` tends to infinity of
the maximum number of edges in an `n`-vertex hypergraph containing no
copy of any family member, divided by `n.choose r`. The extremal number
is set to zero if no hypergraph is admissible. For `n < r`, Lean gives
the normalized term value zero by its convention for division by zero;
these initial terms do not affect the limit.
-/

namespace OMA.S_arxiv_2112_14943

abbrev UniformHypergraph (r n : ℕ) : Type :=
  {E : Finset (Finset (Fin n)) //
    E ⊆ (Finset.univ : Finset (Fin n)).powersetCard r}

abbrev ForbiddenFamily (r : ℕ) : Type :=
  Set (Σ n : ℕ, UniformHypergraph r n)

noncomputable def extremalNumber {r : ℕ} (F : ForbiddenFamily r) (n : ℕ) : ℕ := by
  classical
  let edges := (Finset.univ : Finset (Fin n)).powersetCard r
  exact (edges.powerset.filter (fun E =>
    ∀ H ∈ F, ¬ (∃ f : Fin H.1 ↪ Fin n, ∀ e ∈ H.2.val, e.map f ∈ E))).sup Finset.card

noncomputable def normalizedExtremalNumber {r : ℕ}
    (F : ForbiddenFamily r) (n : ℕ) : ℝ :=
  (extremalNumber F n : ℝ) / (Nat.choose n r : ℝ)

def IsTuranDensity (r : ℕ) (β : ℝ) : Prop :=
  ∃ F : ForbiddenFamily r,
    Filter.Tendsto (normalizedExtremalNumber F) Filter.atTop (nhds β)

def IsJump (r : ℕ) (α : ℝ) : Prop :=
  2 ≤ r ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ β ∈ Set.Ioo α (α + c), ¬ IsTuranDensity r β

theorem main : ∀ r : ℕ, 3 ≤ r → IsJump r ((Nat.factorial r : ℝ) / (r : ℝ) ^ r) := by
  sorry

end OMA.S_arxiv_2112_14943
