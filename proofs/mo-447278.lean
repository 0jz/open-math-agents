import OMAStatements.S_mo_447278
import Mathlib

/-!
Finite verification of the identity for n ≤ 30.

The statement's recursion for the Eulerian numbers recomputes rows exponentially, so the rows are
memoised as lists (`erow`), proved equal to the statement's `eulerian` by induction, and then every
closed numeric fact is evaluated by the kernel. The binomial coefficients are rewritten to
descFactorial / factorial so that they evaluate in linear time as well.
-/

namespace W447278
open OMA.S_mo_447278

/-- Eulerian numbers of the statement vanish above the diagonal. -/
theorem eul_vanish : ∀ n k, n < k → eulerian n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [eulerian]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rw [eulerian, ih (k + 1) (by omega), ih k (by omega)]; simp

/-- Row `n + 1` of the Eulerian triangle from row `n` (entries beyond the list are zero). -/
def estep (n : ℕ) (r : List ℕ) : List ℕ :=
  (List.range (n + 2)).map fun k =>
    match k with
    | 0 => r.getD 0 0
    | k + 1 => (k + 2) * r.getD (k + 1) 0 + (n - k) * r.getD k 0

/-- Memoised rows of the Eulerian triangle. -/
def erow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => estep n (erow n)

theorem erow_spec : ∀ n k, (erow n).getD k 0 = eulerian n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [erow, eulerian]
    | succ k => simp [erow, eulerian]
  | succ n ih =>
    intro k
    have ih' : ∀ k, (erow n)[k]?.getD 0 = eulerian n k := by
      intro k
      rw [← List.getD_eq_getElem?_getD]
      exact ih k
    by_cases hk : k < n + 2
    · cases k with
      | zero => simp [erow, estep, eulerian, ih']
      | succ k =>
        have hk' : k < n + 1 := by omega
        simp [erow, estep, eulerian, ih', hk]
    · have hlen : (erow (n + 1)).length = n + 2 := by simp [erow, estep]
      rw [eul_vanish (n + 1) k (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl

/-! Bernoulli numbers (Mathlib convention B_1 = 1/2), one by one from the defining recursion. -/

theorem b0 : bernoulli' 0 = 1 := bernoulli'_zero

theorem b1 : bernoulli' 1 = 1 / 2 := bernoulli'_one

theorem b2 : bernoulli' 2 = 1 / 6 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1]
  decide +kernel

theorem b3 : bernoulli' 3 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b4 : bernoulli' 4 = -1 / 30 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3]
  decide +kernel

theorem b5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b6 : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5]
  decide +kernel

theorem b7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b8 : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7]
  decide +kernel

theorem b9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b10 : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  decide +kernel

theorem b11 : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b12 : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  decide +kernel

theorem b13 : bernoulli' 13 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b14 : bernoulli' 14 = 7 / 6 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]
  decide +kernel

theorem b15 : bernoulli' 15 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b16 : bernoulli' 16 = -3617 / 510 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
  decide +kernel

theorem b17 : bernoulli' 17 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b18 : bernoulli' 18 = 43867 / 798 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17]
  decide +kernel

theorem b19 : bernoulli' 19 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b20 : bernoulli' 20 = -174611 / 330 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19]
  decide +kernel

theorem b21 : bernoulli' 21 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b22 : bernoulli' 22 = 854513 / 138 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]
  decide +kernel

theorem b23 : bernoulli' 23 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b24 : bernoulli' 24 = -236364091 / 2730 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
    b23]
  decide +kernel

theorem b25 : bernoulli' 25 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b26 : bernoulli' 26 = 8553103 / 6 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
    b23, b24, b25]
  decide +kernel

theorem b27 : bernoulli' 27 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b28 : bernoulli' 28 = -23749461029 / 870 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
    b23, b24, b25, b26, b27]
  decide +kernel

theorem b29 : bernoulli' 29 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)

theorem b30 : bernoulli' 30 = 8615841276005 / 14322 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial,
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
    b23, b24, b25, b26, b27, b28, b29]
  decide +kernel

/-! The alternating row sums of the triangle and the lcm of 1..n+1, by kernel evaluation. -/

theorem s0 : (∑ k ∈ Finset.range (0 + 1), (-1 : ℤ) ^ k * (T 0 k : ℤ)) = 1 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l0 : ((Finset.range (0 + 1)).lcm fun k => k + 1 : ℕ) = 1 := by
  decide +kernel

theorem c0 : bernoulli' 0 = ((∑ k ∈ Finset.range (0 + 1), (-1 : ℤ) ^ k * (T 0 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (0 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b0, s0, l0]
  norm_num

theorem s1 : (∑ k ∈ Finset.range (1 + 1), (-1 : ℤ) ^ k * (T 1 k : ℤ)) = 1 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l1 : ((Finset.range (1 + 1)).lcm fun k => k + 1 : ℕ) = 2 := by
  decide +kernel

theorem c1 : bernoulli' 1 = ((∑ k ∈ Finset.range (1 + 1), (-1 : ℤ) ^ k * (T 1 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (1 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b1, s1, l1]
  norm_num

theorem s2 : (∑ k ∈ Finset.range (2 + 1), (-1 : ℤ) ^ k * (T 2 k : ℤ)) = 1 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l2 : ((Finset.range (2 + 1)).lcm fun k => k + 1 : ℕ) = 6 := by
  decide +kernel

theorem c2 : bernoulli' 2 = ((∑ k ∈ Finset.range (2 + 1), (-1 : ℤ) ^ k * (T 2 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (2 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b2, s2, l2]
  norm_num

theorem s3 : (∑ k ∈ Finset.range (3 + 1), (-1 : ℤ) ^ k * (T 3 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l3 : ((Finset.range (3 + 1)).lcm fun k => k + 1 : ℕ) = 12 := by
  decide +kernel

theorem c3 : bernoulli' 3 = ((∑ k ∈ Finset.range (3 + 1), (-1 : ℤ) ^ k * (T 3 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (3 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b3, s3, l3]
  norm_num

theorem s4 : (∑ k ∈ Finset.range (4 + 1), (-1 : ℤ) ^ k * (T 4 k : ℤ)) = -2 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l4 : ((Finset.range (4 + 1)).lcm fun k => k + 1 : ℕ) = 60 := by
  decide +kernel

theorem c4 : bernoulli' 4 = ((∑ k ∈ Finset.range (4 + 1), (-1 : ℤ) ^ k * (T 4 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (4 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b4, s4, l4]
  norm_num

theorem s5 : (∑ k ∈ Finset.range (5 + 1), (-1 : ℤ) ^ k * (T 5 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l5 : ((Finset.range (5 + 1)).lcm fun k => k + 1 : ℕ) = 60 := by
  decide +kernel

theorem c5 : bernoulli' 5 = ((∑ k ∈ Finset.range (5 + 1), (-1 : ℤ) ^ k * (T 5 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (5 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b5, s5, l5]
  norm_num

theorem s6 : (∑ k ∈ Finset.range (6 + 1), (-1 : ℤ) ^ k * (T 6 k : ℤ)) = 10 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l6 : ((Finset.range (6 + 1)).lcm fun k => k + 1 : ℕ) = 420 := by
  decide +kernel

theorem c6 : bernoulli' 6 = ((∑ k ∈ Finset.range (6 + 1), (-1 : ℤ) ^ k * (T 6 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (6 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b6, s6, l6]
  norm_num

theorem s7 : (∑ k ∈ Finset.range (7 + 1), (-1 : ℤ) ^ k * (T 7 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l7 : ((Finset.range (7 + 1)).lcm fun k => k + 1 : ℕ) = 840 := by
  decide +kernel

theorem c7 : bernoulli' 7 = ((∑ k ∈ Finset.range (7 + 1), (-1 : ℤ) ^ k * (T 7 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (7 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b7, s7, l7]
  norm_num

theorem s8 : (∑ k ∈ Finset.range (8 + 1), (-1 : ℤ) ^ k * (T 8 k : ℤ)) = -84 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l8 : ((Finset.range (8 + 1)).lcm fun k => k + 1 : ℕ) = 2520 := by
  decide +kernel

theorem c8 : bernoulli' 8 = ((∑ k ∈ Finset.range (8 + 1), (-1 : ℤ) ^ k * (T 8 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (8 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b8, s8, l8]
  norm_num

theorem s9 : (∑ k ∈ Finset.range (9 + 1), (-1 : ℤ) ^ k * (T 9 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l9 : ((Finset.range (9 + 1)).lcm fun k => k + 1 : ℕ) = 2520 := by
  decide +kernel

theorem c9 : bernoulli' 9 = ((∑ k ∈ Finset.range (9 + 1), (-1 : ℤ) ^ k * (T 9 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (9 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b9, s9, l9]
  norm_num

theorem s10 : (∑ k ∈ Finset.range (10 + 1), (-1 : ℤ) ^ k * (T 10 k : ℤ)) = 2100 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l10 : ((Finset.range (10 + 1)).lcm fun k => k + 1 : ℕ) = 27720 := by
  decide +kernel

theorem c10 : bernoulli' 10 = ((∑ k ∈ Finset.range (10 + 1), (-1 : ℤ) ^ k * (T 10 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (10 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b10, s10, l10]
  norm_num

theorem s11 : (∑ k ∈ Finset.range (11 + 1), (-1 : ℤ) ^ k * (T 11 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l11 : ((Finset.range (11 + 1)).lcm fun k => k + 1 : ℕ) = 27720 := by
  decide +kernel

theorem c11 : bernoulli' 11 = ((∑ k ∈ Finset.range (11 + 1), (-1 : ℤ) ^ k * (T 11 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (11 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b11, s11, l11]
  norm_num

theorem s12 : (∑ k ∈ Finset.range (12 + 1), (-1 : ℤ) ^ k * (T 12 k : ℤ)) = -91212 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l12 : ((Finset.range (12 + 1)).lcm fun k => k + 1 : ℕ) = 360360 := by
  decide +kernel

theorem c12 : bernoulli' 12 = ((∑ k ∈ Finset.range (12 + 1), (-1 : ℤ) ^ k * (T 12 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (12 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b12, s12, l12]
  norm_num

theorem s13 : (∑ k ∈ Finset.range (13 + 1), (-1 : ℤ) ^ k * (T 13 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l13 : ((Finset.range (13 + 1)).lcm fun k => k + 1 : ℕ) = 360360 := by
  decide +kernel

theorem c13 : bernoulli' 13 = ((∑ k ∈ Finset.range (13 + 1), (-1 : ℤ) ^ k * (T 13 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (13 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b13, s13, l13]
  norm_num

theorem s14 : (∑ k ∈ Finset.range (14 + 1), (-1 : ℤ) ^ k * (T 14 k : ℤ)) = 420420 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l14 : ((Finset.range (14 + 1)).lcm fun k => k + 1 : ℕ) = 360360 := by
  decide +kernel

theorem c14 : bernoulli' 14 = ((∑ k ∈ Finset.range (14 + 1), (-1 : ℤ) ^ k * (T 14 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (14 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b14, s14, l14]
  norm_num

theorem s15 : (∑ k ∈ Finset.range (15 + 1), (-1 : ℤ) ^ k * (T 15 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l15 : ((Finset.range (15 + 1)).lcm fun k => k + 1 : ℕ) = 720720 := by
  decide +kernel

theorem c15 : bernoulli' 15 = ((∑ k ∈ Finset.range (15 + 1), (-1 : ℤ) ^ k * (T 15 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (15 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b15, s15, l15]
  norm_num

theorem s16 : (∑ k ∈ Finset.range (16 + 1), (-1 : ℤ) ^ k * (T 16 k : ℤ)) = -86894808 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l16 : ((Finset.range (16 + 1)).lcm fun k => k + 1 : ℕ) = 12252240 := by
  decide +kernel

theorem c16 : bernoulli' 16 = ((∑ k ∈ Finset.range (16 + 1), (-1 : ℤ) ^ k * (T 16 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (16 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b16, s16, l16]
  norm_num

theorem s17 : (∑ k ∈ Finset.range (17 + 1), (-1 : ℤ) ^ k * (T 17 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l17 : ((Finset.range (17 + 1)).lcm fun k => k + 1 : ℕ) = 12252240 := by
  decide +kernel

theorem c17 : bernoulli' 17 = ((∑ k ∈ Finset.range (17 + 1), (-1 : ℤ) ^ k * (T 17 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (17 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b17, s17, l17]
  norm_num

theorem s18 : (∑ k ∈ Finset.range (18 + 1), (-1 : ℤ) ^ k * (T 18 k : ℤ)) = 12796881240 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l18 : ((Finset.range (18 + 1)).lcm fun k => k + 1 : ℕ) = 232792560 := by
  decide +kernel

theorem c18 : bernoulli' 18 = ((∑ k ∈ Finset.range (18 + 1), (-1 : ℤ) ^ k * (T 18 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (18 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b18, s18, l18]
  norm_num

theorem s19 : (∑ k ∈ Finset.range (19 + 1), (-1 : ℤ) ^ k * (T 19 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l19 : ((Finset.range (19 + 1)).lcm fun k => k + 1 : ℕ) = 232792560 := by
  decide +kernel

theorem c19 : bernoulli' 19 = ((∑ k ∈ Finset.range (19 + 1), (-1 : ℤ) ^ k * (T 19 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (19 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b19, s19, l19]
  norm_num

theorem s20 : (∑ k ∈ Finset.range (20 + 1), (-1 : ℤ) ^ k * (T 20 k : ℤ)) = -123176186952 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l20 : ((Finset.range (20 + 1)).lcm fun k => k + 1 : ℕ) = 232792560 := by
  decide +kernel

theorem c20 : bernoulli' 20 = ((∑ k ∈ Finset.range (20 + 1), (-1 : ℤ) ^ k * (T 20 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (20 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b20, s20, l20]
  norm_num

theorem s21 : (∑ k ∈ Finset.range (21 + 1), (-1 : ℤ) ^ k * (T 21 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l21 : ((Finset.range (21 + 1)).lcm fun k => k + 1 : ℕ) = 232792560 := by
  decide +kernel

theorem c21 : bernoulli' 21 = ((∑ k ∈ Finset.range (21 + 1), (-1 : ℤ) ^ k * (T 21 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (21 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b21, s21, l21]
  norm_num

theorem s22 : (∑ k ∈ Finset.range (22 + 1), (-1 : ℤ) ^ k * (T 22 k : ℤ)) = 33154044803880 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l22 : ((Finset.range (22 + 1)).lcm fun k => k + 1 : ℕ) = 5354228880 := by
  decide +kernel

theorem c22 : bernoulli' 22 = ((∑ k ∈ Finset.range (22 + 1), (-1 : ℤ) ^ k * (T 22 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (22 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b22, s22, l22]
  norm_num

theorem s23 : (∑ k ∈ Finset.range (23 + 1), (-1 : ℤ) ^ k * (T 23 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l23 : ((Finset.range (23 + 1)).lcm fun k => k + 1 : ℕ) = 5354228880 := by
  decide +kernel

theorem c23 : bernoulli' 23 = ((∑ k ∈ Finset.range (23 + 1), (-1 : ℤ) ^ k * (T 23 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (23 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b23, s23, l23]
  norm_num

theorem s24 : (∑ k ∈ Finset.range (24 + 1), (-1 : ℤ) ^ k * (T 24 k : ℤ)) = -2317852458291480 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l24 : ((Finset.range (24 + 1)).lcm fun k => k + 1 : ℕ) = 26771144400 := by
  decide +kernel

theorem c24 : bernoulli' 24 = ((∑ k ∈ Finset.range (24 + 1), (-1 : ℤ) ^ k * (T 24 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (24 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b24, s24, l24]
  norm_num

theorem s25 : (∑ k ∈ Finset.range (25 + 1), (-1 : ℤ) ^ k * (T 25 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l25 : ((Finset.range (25 + 1)).lcm fun k => k + 1 : ℕ) = 26771144400 := by
  decide +kernel

theorem c25 : bernoulli' 25 = ((∑ k ∈ Finset.range (25 + 1), (-1 : ℤ) ^ k * (T 25 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (25 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b25, s25, l25]
  norm_num

theorem s26 : (∑ k ∈ Finset.range (26 + 1), (-1 : ℤ) ^ k * (T 26 k : ℤ)) = 114488177740536600 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l26 : ((Finset.range (26 + 1)).lcm fun k => k + 1 : ℕ) = 80313433200 := by
  decide +kernel

theorem c26 : bernoulli' 26 = ((∑ k ∈ Finset.range (26 + 1), (-1 : ℤ) ^ k * (T 26 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (26 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b26, s26, l26]
  norm_num

theorem s27 : (∑ k ∈ Finset.range (27 + 1), (-1 : ℤ) ^ k * (T 27 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l27 : ((Finset.range (27 + 1)).lcm fun k => k + 1 : ℕ) = 80313433200 := by
  decide +kernel

theorem c27 : bernoulli' 27 = ((∑ k ∈ Finset.range (27 + 1), (-1 : ℤ) ^ k * (T 27 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (27 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b27, s27, l27]
  norm_num

theorem s28 : (∑ k ∈ Finset.range (28 + 1), (-1 : ℤ) ^ k * (T 28 k : ℤ)) = -63580025062953158760 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l28 : ((Finset.range (28 + 1)).lcm fun k => k + 1 : ℕ) = 2329089562800 := by
  decide +kernel

theorem c28 : bernoulli' 28 = ((∑ k ∈ Finset.range (28 + 1), (-1 : ℤ) ^ k * (T 28 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (28 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b28, s28, l28]
  norm_num

theorem s29 : (∑ k ∈ Finset.range (29 + 1), (-1 : ℤ) ^ k * (T 29 k : ℤ)) = 0 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l29 : ((Finset.range (29 + 1)).lcm fun k => k + 1 : ℕ) = 2329089562800 := by
  decide +kernel

theorem c29 : bernoulli' 29 = ((∑ k ∈ Finset.range (29 + 1), (-1 : ℤ) ^ k * (T 29 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (29 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b29, s29, l29]
  norm_num

theorem s30 : (∑ k ∈ Finset.range (30 + 1), (-1 : ℤ) ^ k * (T 30 k : ℤ)) = 43435207772044760997000 := by
  simp only [T, bracket, ← erow_spec, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem l30 : ((Finset.range (30 + 1)).lcm fun k => k + 1 : ℕ) = 72201776446800 := by
  decide +kernel

theorem c30 : bernoulli' 30 = ((∑ k ∈ Finset.range (30 + 1), (-1 : ℤ) ^ k * (T 30 k : ℤ) : ℤ) : ℚ) /
    (((Finset.range (30 + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  rw [b30, s30, l30]
  norm_num

end W447278

theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  interval_cases n
  · exact W447278.c0
  · exact W447278.c1
  · exact W447278.c2
  · exact W447278.c3
  · exact W447278.c4
  · exact W447278.c5
  · exact W447278.c6
  · exact W447278.c7
  · exact W447278.c8
  · exact W447278.c9
  · exact W447278.c10
  · exact W447278.c11
  · exact W447278.c12
  · exact W447278.c13
  · exact W447278.c14
  · exact W447278.c15
  · exact W447278.c16
  · exact W447278.c17
  · exact W447278.c18
  · exact W447278.c19
  · exact W447278.c20
  · exact W447278.c21
  · exact W447278.c22
  · exact W447278.c23
  · exact W447278.c24
  · exact W447278.c25
  · exact W447278.c26
  · exact W447278.c27
  · exact W447278.c28
  · exact W447278.c29
  · exact W447278.c30
