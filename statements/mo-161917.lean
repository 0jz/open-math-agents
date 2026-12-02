import Mathlib

/-!
# Assigning unique binary strings to the squares of a chessboard s.t. inter-string Hamming distances are the same as inter-square Manhattan distances

Source: https://mathoverflow.net/questions/161917
Credit: @bufoproover

Consider a chessboard with positive integer side lengths n₁ and n₂. Index
each axis from zero up to, but not including, its side length. Assign each
square a binary string of the same nonnegative integer length L, allowing the
empty string when L = 0. Distinct squares must receive distinct strings.

Fix any integer cutoff C. For every pair of squares, let H be the sum of the
absolute differences of their two coordinates. If H ≤ C, their strings must
differ in exactly H bit positions. There is no distance requirement when
H > C. Given the counting lower bound L ≥ ln(n₁ × n₂) / ln(2), what is the
minimum L, and how can one construct an assignment that attains it? The source
is especially interested in small cutoffs.

The statement gives the minimum and an attaining assignment by a finite
recurrence. For C ≤ 0, use the ceiling of the base-two logarithm of the
number of squares and encode the row-major index. For C > 0, compute a
dimension and a labeling for each axis separately, and concatenate their
labels. For C = 1 or 2, an axis of length n uses the ceiling of the base-two
logarithm of n and the binary reflected Gray code.

For larger C, start each axis path at the all-zero vertex. At each step, try
bit positions in increasing order, rejecting a flip if it occurs among the
previous C − 1 flips or leads to an already visited vertex. The recurrence
returns the first continuation with enough steps, or reports failure.
The dimension is the larger of the counting bound for the axis and
min(C, n − 1), plus the number of failed dimensions from that lower bound
through n − 2. Use the returned path at that dimension to label the axis.
Bit positions are numbered from zero, starting at the least significant bit
in each binary encoding.
-/

namespace OMA.S_mo_161917

def axisPath (d c : ℕ) : ℕ → ℕ → Finset ℕ → List ℕ → Option (List ℕ)
  | 0, v, _, _ => some [v]
  | t + 1, v, seen, recent =>
      (List.range d).findSome? fun b =>
        let w := Nat.xor v (2 ^ b)
        if b ∈ recent ∨ w ∈ seen then none
        else
          (axisPath d c t w (insert w seen) ((b :: recent).take (c - 1))).map
            (fun rest => v :: rest)

def axisDimension (n c : ℕ) : ℕ :=
  if c ≤ 2 then Nat.clog 2 n
  else
    let lo := max (Nat.clog 2 n) (min c (n - 1))
    lo + ((Finset.range (n - 1)).filter
      (fun d => lo ≤ d ∧ axisPath d c (n - 1) 0 {0} [] = none)).card

def axisVertex (n c : ℕ) (i : Fin n) : ℕ :=
  if c ≤ 2 then Nat.xor i.val (i.val / 2)
  else
    let vs := (axisPath (axisDimension n c) c (n - 1) 0 {0} []).getD []
    (vs[i.val]?).getD 0

def answerLength (n₁ n₂ : ℕ) (C : ℤ) : ℕ :=
  if C ≤ 0 then Nat.clog 2 (n₁ * n₂)
  else axisDimension n₁ C.toNat + axisDimension n₂ C.toNat

def answerLabel (n₁ n₂ : ℕ) (C : ℤ) (a : Fin n₁ × Fin n₂)
    (k : Fin (answerLength n₁ n₂ C)) : Bool :=
  if C ≤ 0 then (a.1.val * n₂ + a.2.val).testBit k.val
  else
    let d₁ := axisDimension n₁ C.toNat
    if k.val < d₁ then (axisVertex n₁ C.toNat a.1).testBit k.val
    else (axisVertex n₂ C.toNat a.2).testBit (k.val - d₁)

def ValidLabeling {n₁ n₂ L : ℕ} (C : ℤ)
    (f : Fin n₁ × Fin n₂ → Fin L → Bool) : Prop :=
  Function.Injective f ∧
    ∀ a b : Fin n₁ × Fin n₂,
      let H := Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val
      (H : ℤ) ≤ C → hammingDist (f a) (f b) = H

theorem main :
    ∀ (n₁ n₂ : ℕ), 0 < n₁ → 0 < n₂ → ∀ C : ℤ,
      ValidLabeling C (answerLabel n₁ n₂ C) ∧
        ∀ (L : ℕ) (f : Fin n₁ × Fin n₂ → Fin L → Bool),
          ValidLabeling C f → answerLength n₁ n₂ C ≤ L := by
  sorry

end OMA.S_mo_161917
