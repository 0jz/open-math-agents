import Mathlib

/-!
# A157795: Largest upward-triangle-free subset of the discrete triangular grid

Source: https://oeis.org/A157795
Credit: @bufoproover

For every nonnegative integer n, starting at n = 0, determine the largest
cardinality of a subset of the grid of nonnegative integer triples (a, b, c)
with a + b + c = n that contains no upward-pointing triangle. An upward-pointing
triangle consists of the three vertices (a + r, b, c), (a, b + r, c), and
(a, b, c + r), where a, b, c are nonnegative integers and r is a positive
integer. For a triangle in the grid, r runs from 1 through n and the base
triple satisfies a + b + c = n - r. A proposed value must be attained by
an admissible subset, and no admissible subset may have larger cardinality.

The entry credits the n = 3 case to Fujimura and mentions the hyper-optimistic
density Hales–Jewett conjecture as a related problem.

The exact value is expressed here by inclusion–exclusion over subfamilies of
upward-pointing triangles. With m grid points and base B = 2^m + 1, a
subfamily of f triangles whose union has u vertices contributes
(-1)^f B^u (1 + B)^(m - u). The answer is the floor of the base-B logarithm
of the sum of these contributions, including the empty subfamily.
-/

namespace OMA.S_oeis_a157795

abbrev GridPoint := ℕ × ℕ × ℕ

def grid (n : ℕ) : Finset GridPoint :=
  let t := Finset.range (n + 1)
  (t.product (t.product t)).filter (fun p => p.1 + p.2.1 + p.2.2 = n)

def TriangleFree (s : Finset GridPoint) : Prop :=
  ∀ a b c r : ℕ, 0 < r →
    ¬ ((a + r, b, c) ∈ s ∧ (a, b + r, c) ∈ s ∧ (a, b, c + r) ∈ s)

def upwardTriangles (n : ℕ) : Finset (Finset GridPoint) :=
  (Finset.range n).biUnion fun i =>
    let r := i + 1
    (grid (n - r)).image fun p =>
      {(p.1 + r, p.2.1, p.2.2), (p.1, p.2.1 + r, p.2.2),
        (p.1, p.2.1, p.2.2 + r)}

def exactValue (n : ℕ) : ℕ :=
  let m := (grid n).card
  let base : ℕ := 2 ^ m + 1
  let total : ℤ := (upwardTriangles n).powerset.sum fun family =>
    let u := (family.biUnion fun t => t).card
    (-1 : ℤ) ^ family.card * (base : ℤ) ^ u * (1 + (base : ℤ)) ^ (m - u)
  Nat.log base total.toNat

theorem main :
    ∀ n : ℕ, IsGreatest
      {k : ℕ | ∃ s : Finset GridPoint, s ⊆ grid n ∧ TriangleFree s ∧ s.card = k}
      (exactValue n) := by
  sorry

end OMA.S_oeis_a157795
