import Mathlib

/-!
# Several convex polytopes in a simplex; fix an extreme point for each; how many can be supported by a function monotonic on all line segments?

Source: https://mathoverflow.net/questions/298732
Credit: @bufoproover

Let Δ consist of the points of ℝ^N with nonnegative coordinates whose sum
is at most 1. Coordinates run from 1 to N in the source and are indexed by
`Fin N` in Lean.

An admissible function f is continuous on Δ. For all x, y in Δ and all
real t with 0 < t < 1, write z = t x + (1 − t) y. If f(x) = f(y), then
f(z) = f(x); if f(x) > f(y), then f(z) < f(x). There must also be distinct
x and y in Δ with different values. The Lean function is defined on the
ambient space, but its values outside Δ are unrestricted.

Given M distinct pairs (x, A), where A is a convex polytope contained in Δ
and x is an extreme point of A, and an integer K ≤ M, give necessary and
sufficient conditions for the maximum number of successful pairs to equal
K. A polytope is the convex hull of a finite set, and pairs are
distinguished by the point and the polytope itself, not by a choice of
generators. A pair succeeds if x maximizes f on A, with ties allowed. The
same admissible f is used for all pairs. Equality to K means that K is
attained and no admissible function yields a larger count.

The finite criterion in `main` uses the vertices of Δ and of all the
polytopes in the collection. Put these test points into at least two
nonempty blocks, ranked from lowest to highest by `Fin L`; ranks outside
the test points are irrelevant. For each block except the lowest, require
an affine form that is zero on its own block, negative on earlier blocks,
and positive on later blocks. For the lowest block, require instead a cut
that is strictly negative on that block and positive on all later blocks.
This allows the minimum level of f to be flat on a region rather than
forcing it into a hyperplane. At every vertex of Δ, the affine forms must
be strictly decreasing in block order. A pair counts for such a
partition if its marked vertex has the highest rank among the vertices
of its polytope, with ties allowed. The criterion is that K is the
greatest attained count over these partitions.
-/

namespace OMA.S_mo_298732

abbrev Point (N : ℕ) := Fin N → ℝ

abbrev MarkedSet (N : ℕ) := Point N × Set (Point N)

def simplex (N : ℕ) : Set (Point N) :=
  {x | (∀ j : Fin N, 0 ≤ x j) ∧ Finset.univ.sum x ≤ 1}

def IsPolytope {N : ℕ} (A : Set (Point N)) : Prop :=
  ∃ V : Finset (Point N), A = convexHull ℝ (V : Set (Point N))

def Admissible {N : ℕ} (f : Point N → ℝ) : Prop :=
  ContinuousOn f (simplex N) ∧
    (∀ x ∈ simplex N, ∀ y ∈ simplex N, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (f x = f y → f x = f (t • x + (1 - t) • y)) ∧
      (f x > f y → f x > f (t • x + (1 - t) • y))) ∧
    (∃ x ∈ simplex N, ∃ y ∈ simplex N, x ≠ y ∧ f x ≠ f y)

def testPoints {N : ℕ} (S : Finset (MarkedSet N)) : Set (Point N) :=
  Set.extremePoints ℝ (simplex N) ∪
    {z | ∃ p ∈ S, z ∈ Set.extremePoints ℝ p.2}

def Feasible {N L : ℕ} (S : Finset (MarkedSet N)) (r : Point N → Fin L) : Prop :=
  2 ≤ L ∧
    (∀ j : Fin L, ∃ z ∈ testPoints S, r z = j) ∧
    (∃ h : Fin L → AffineMap ℝ (Point N) ℝ,
      (∀ z ∈ testPoints S, ∀ j : Fin L,
        (r z = j → (if j.val = 0 then h j z < 0 else h j z = 0)) ∧
        (r z < j → h j z < 0) ∧
        (j < r z → 0 < h j z)) ∧
      (∀ v ∈ Set.extremePoints ℝ (simplex N), ∀ i j : Fin L,
        i < j → h j v < h i v))

noncomputable def score {N : ℕ} (S : Finset (MarkedSet N))
    (wins : MarkedSet N → Prop) : ℤ := by
  classical
  exact Int.ofNat (S.filter wins).card

theorem main :
    ∀ (N M : ℕ) (S : Finset (MarkedSet N)) (K : ℤ),
      S.card = M →
      (∀ p ∈ S, IsPolytope p.2 ∧ p.2 ⊆ simplex N ∧
        p.1 ∈ Set.extremePoints ℝ p.2) →
      K ≤ (M : ℤ) →
      (IsGreatest
        {k : ℤ | ∃ f : Point N → ℝ, Admissible f ∧
          k = score S (fun p => IsMaxOn f p.2 p.1)} K ↔
       IsGreatest
        {k : ℤ | ∃ (L : ℕ) (r : Point N → Fin L), Feasible S r ∧
          k = score S (fun p => IsMaxOn r (Set.extremePoints ℝ p.2) p.1)} K) := by
  sorry

end OMA.S_mo_298732
