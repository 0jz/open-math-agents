import Mathlib

/-!
# Maximal number of sets, obtained as intersections of semiintervals of k linear orders

Source: https://mathoverflow.net/questions/314495
Credit: @bufoproover

Given an n-element set S and a fixed positive integer k, for example k = 3,
find k linear orders on S that asymptotically maximize the number of feasible
subsets. A subset is feasible if it is the intersection, over the k orders, of
the initial intervals ending at some choice of one element of S per order.
Determine the leading coefficient c_k in the optimal count
N_{n,k} = c_k n^k + o(n^k) as n tends to infinity, and describe orders that
attain it asymptotically.

The ground set is `Fin n` and the orders are indexed by `Fin k`, both starting
at zero. A permutation sends an element to its rank, with smaller ranks
coming first. The orders need not be distinct. Initial intervals include their
endpoints. The count is of distinct subsets, and the empty set counts only
if some endpoint tuple produces it. Dividing the counts by n^k expresses
the little-o condition as convergence; the term at n = 0 does not affect it.

The answer is expressed by an explicit series and a block construction.
For a family of permutations on m elements, let G count the k-element subsets
whose maxima in the k orders are all different. Weight that family by
2^(k m^2 G). Let A(m,k) be the weighted mean of G divided by m^k, using all
permutation families. The formula for c_k starts at A(1,k) and adds the
successive differences A(2^(j+1),k) - A(2^j,k) for j starting at zero.
Thus the series uses only finite sums of integers and rational arithmetic
for its terms, not finite extremal counts. The partial sum ending at
m = 2^j is within k(k-1)/(2m) + 2^(-m) of c_k.

For the construction on n elements, take m = 1 + Nat.log2 n and group the
elements by their labels modulo m. On the block labels use a permutation
family whose G is at least the weighted mean of G. To specify a single
family, take the greatest code among those passing this test: in base m+1,
the digit at position i*m+x is the rank of block x in order i. Within each
block use increasing ground-set labels in every order. The theorem states
that these orders attain the same coefficient given by the series as the
finite maxima do.
-/

namespace OMA.S_mo_314495

open Filter
open scoped Topology BigOperators

abbrev OrderFamily (n k : ℕ) := Fin k → Equiv.Perm (Fin n)

noncomputable def feasibleCount {n k : ℕ} (key : Fin k → Fin n → ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin k → Fin n)).image fun endpoints =>
    (Finset.univ : Finset (Fin n)).filter fun x =>
      ∀ i : Fin k, key i x ≤ key i (endpoints i)).card

noncomputable def maxFeasibleCount (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ : Finset (OrderFamily n k)).sup fun p =>
    feasibleCount (fun i x => (p i x).val)

noncomputable def goodCount {m k : ℕ} (p : OrderFamily m k) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin k → Fin m)).filter fun a =>
    Function.Injective a ∧ ∀ i j : Fin k, p i (a j) ≤ p i (a i)).card

noncomputable def weight {m k : ℕ} (p : OrderFamily m k) : ℕ :=
  2 ^ (k * m ^ 2 * goodCount p)

noncomputable def totalWeight (m k : ℕ) : ℕ :=
  (Finset.univ : Finset (OrderFamily m k)).sum fun p => weight p

noncomputable def weightedScore (m k : ℕ) : ℕ :=
  (Finset.univ : Finset (OrderFamily m k)).sum fun p => weight p * goodCount p

noncomputable def finiteAverage (m k : ℕ) : ℝ :=
  (weightedScore m k : ℝ) / ((totalWeight m k : ℝ) * (m : ℝ) ^ k)

noncomputable def coefficient (k : ℕ) : ℝ :=
  finiteAverage 1 k +
    tsum (fun j : ℕ => finiteAverage (2 ^ (j + 1)) k - finiteAverage (2 ^ j) k)

def familyCode {m k : ℕ} (p : OrderFamily m k) : ℕ :=
  (Finset.univ : Finset (Fin k)).sum fun i =>
    (Finset.univ : Finset (Fin m)).sum fun x =>
      (p i x).val * (m + 1) ^ (i.val * m + x.val)

noncomputable def templateCode (m k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (OrderFamily m k)).filter fun p =>
    weightedScore m k ≤ goodCount p * totalWeight m k).sup fun p => familyCode p

noncomputable def blockKeys (n k : ℕ) (i : Fin k) (x : Fin n) : ℕ :=
  let m := Nat.log2 n + 1
  let r := (templateCode m k / (m + 1) ^ (i.val * m + x.val % m)) % (m + 1)
  n * r + x.val

theorem main : ∀ k : ℕ, 0 < k →
    (∀ (n : ℕ) (i : Fin k), Function.Injective (blockKeys n k i)) ∧
    Tendsto (fun n : ℕ => (maxFeasibleCount n k : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 (coefficient k)) ∧
    Tendsto (fun n : ℕ => (feasibleCount (blockKeys n k) : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 (coefficient k)) := by
  sorry

end OMA.S_mo_314495
