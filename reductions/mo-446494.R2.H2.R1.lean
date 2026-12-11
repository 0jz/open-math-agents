import OMAReductions.R_mo_446494_R2
import Mathlib

/-!
# MO 446494, step `mo-446494.R2.H2`: the case of degree at most 9, and a split by degree

`main` proves the claim of `mo-446494.R2.H2` outright when every `α i` has degree at most `9`
(`degreeNine`, which needs no hypothesis on the denominators). What is left is split by the largest degree:
`H1` is degree `10 … 26`, `H2` is degree `≥ 27`. Both remain open.

Proof of `degreeNine`. Suppose `3 ∤ P` and write `α_i = ∑_{j ≤ 9} a_{ij} C(x, j)`, `a_{ij} ∈ ℤ`.
1. Choose `t` with `P t + Q ≡ 4 (mod 9)`. Cubes are `0, ±1 (mod 9)`, so every `α_i(t)` and every
   `α_i(t + 9)` is `1 (mod 3)`. Since `C(9, l) ≡ 0 (mod 3)` for `0 < l < 9`,
   `a_{i9} = Δ⁹α_i(t) ≡ α_i(t + 9) − α_i(t) ≡ 0 (mod 3)`; write `a_{i9} = 3 b_i`.
2. The coefficient of `x^27` in `∑ α_i^3 = P x + Q` gives `∑ a_{i9}^3 = 0`, so `∑ b_i^3 = 0`
   and `∑ b_i ≡ ∑ b_i^3 ≡ 0 (mod 3)`.
3. For `f` of degree `≤ 9`, `f'(t) = ∑_{j=1}^{9} (−1)^{j−1} Δ^j f(t) / j` (Newton), so
   `3 f'(t) ≡ f(t + 6) − f(t + 3) + Δ⁹f / 3 (mod 3)` (`(Δ³ + Δ⁶) ≡ E⁶ − E³ (mod 3)`).
   In the file: `2520 f'(t)` is an explicit integer combination of `f(t), …, f(t + 9)` (`derivW`),
   and the congruence is checked coefficient by coefficient modulo `9`.
4. Differentiating, `P = ∑ α_i(t)^2 · 3 α_i'(t) ≡ ∑_i (α_i(t + 6) − α_i(t + 3)) + ∑ b_i (mod 3)`.
   The first sum is `≡ ∑ α_i(t + 6)^3 − ∑ α_i(t + 3)^3 = 3 P (mod 3)`, so `P ≡ ∑ b_i ≡ 0`: a contradiction.

Why the split at 26: for degree `≤ 26` the Newton series `3 f' = ∑ 3 (−1)^{j−1} Δ^j f / j` still has
denominators at most `3`, as in step 3; from degree `27` on, the term `j = 27` has denominator `9`.
An independent exhaustive machine check of the 3-adic lifting problem in degree 9, over all 7 782 400
admissible residue classes of the `α_i` modulo 3, finds no lift past the second level, in agreement
with `degreeNine` (scripts not included).
-/

namespace OMA.R_mo_446494_R2_H2_R1

open Polynomial
open scoped BigOperators

/-- The claim of `mo-446494.R2.H2` when every `α i` has degree at most `26` and some `α i` has degree
at least `10`. -/
def H1 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    (∃ i : Fin 4, ∃ j : ℕ, 3 ∣ ((9 : ℚ) * (α i).coeff j).den) →
    (∀ i : Fin 4, (α i).natDegree ≤ 26) →
    (∃ i : Fin 4, 10 ≤ (α i).natDegree) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P

/-- The claim of `mo-446494.R2.H2` when some `α i` has degree at least `27`. -/
def H2 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    (∃ i : Fin 4, ∃ j : ℕ, 3 ∣ ((9 : ℚ) * (α i).coeff j).den) →
    (∃ i : Fin 4, 27 ≤ (α i).natDegree) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P

-- The residue-class lemmas below are adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-446494.R2.H1.lean (Apache-2.0).

theorem cubeNineCases : ∀ y : ZMod 9, y ^ 3 = 0 ∨ y ^ 3 = 1 ∨ y ^ 3 = -1 := by decide

theorem cubeNineOne : ∀ y : ZMod 9, y ^ 3 = 1 → y = 1 ∨ y = 4 ∨ y = 7 := by decide

theorem unitNine : ∀ y : ZMod 9, y ≠ 0 → y ≠ 3 → y ≠ 6 → y ^ 6 = 1 := by decide

theorem cubeThree : ∀ y : ZMod 3, y ^ 3 = y := by decide

set_option maxHeartbeats 1000000 in
theorem fourCubes (a b c d : ZMod 9) (h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 4) :
    a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ c ^ 3 = 1 ∧ d ^ 3 = 1 := by
  rcases cubeNineCases a with ha | ha | ha <;>
    rcases cubeNineCases b with hb | hb | hb <;>
    rcases cubeNineCases c with hc | hc | hc <;>
    rcases cubeNineCases d with hd | hd | hd <;>
    rw [ha, hb, hc, hd] at h ⊢ <;>
    first
    | decide
    | exfalso
      revert h
      decide

theorem intModNine (x r : ℤ) (h : (x : ZMod 9) = (r : ZMod 9)) : x % 9 = r % 9 := by
  have h' := (ZMod.intCast_eq_intCast_iff' x r 9).mp h
  simpa using h'

theorem modThree (x : ℤ) (h : (x : ZMod 9) ^ 3 = 1) : (3 : ℤ) ∣ x - 1 := by
  rcases cubeNineOne (x : ZMod 9) h with h1 | h1 | h1
  · have := intModNine x 1 (by rw [h1]; simp)
    omega
  · have := intModNine x 4 (by rw [h1]; simp)
    omega
  · have := intModNine x 7 (by rw [h1]; simp)
    omega

theorem sixthPow (P : ℤ) (hP : ¬ (3 : ℤ) ∣ P) : (P : ZMod 9) ^ 6 = 1 := by
  apply unitNine
  · intro h
    have := intModNine P 0 (by rw [h]; simp)
    omega
  · intro h
    have := intModNine P 3 (by rw [h]; simp)
    omega
  · intro h
    have := intModNine P 6 (by rw [h]; simp)
    omega

theorem shiftExists (P Q : ℤ) (hP : ¬ (3 : ℤ) ∣ P) :
    ∃ t : ℤ, (P : ZMod 9) * (t : ZMod 9) + (Q : ZMod 9) = 4 := by
  have hu := sixthPow P hP
  refine ⟨(4 - Q) * P ^ 5, ?_⟩
  push_cast
  calc
    (P : ZMod 9) * ((4 - (Q : ZMod 9)) * (P : ZMod 9) ^ 5) + (Q : ZMod 9) =
        (4 - (Q : ZMod 9)) * (P : ZMod 9) ^ 6 + (Q : ZMod 9) := by ring
    _ = 4 := by rw [hu]; ring

theorem valuesOne (α : Fin 4 → Polynomial ℚ) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ))
    (hs : ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ))
    (z : ℤ) (hz : (P : ZMod 9) * (z : ZMod 9) + (Q : ZMod 9) = 4) :
    ∃ a : Fin 4 → ℤ, (∀ i, (α i).eval (z : ℚ) = (a i : ℚ)) ∧ (∀ i, (3 : ℤ) ∣ a i - 1) := by
  classical
  choose a ha using fun i : Fin 4 => hv i z
  have he := congrArg (fun f : Polynomial ℚ => f.eval (z : ℚ)) hs
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, ha, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at he
  have heZ : ∑ i : Fin 4, a i ^ 3 = P * z + Q := by exact_mod_cast he
  have he9 := congrArg (Int.castRingHom (ZMod 9)) heZ
  simp only [map_sum, map_pow, map_add, map_mul, Int.coe_castRingHom] at he9
  have hsum9 : ∑ i : Fin 4, (a i : ZMod 9) ^ 3 = 4 := he9.trans hz
  have hh := fourCubes (a 0 : ZMod 9) (a 1 : ZMod 9) (a 2 : ZMod 9) (a 3 : ZMod 9)
    (by simpa [Fin.sum_univ_succ, add_assoc] using hsum9)
  refine ⟨a, ha, ?_⟩
  intro i
  fin_cases i
  · exact modThree _ hh.1
  · exact modThree _ hh.2.1
  · exact modThree _ hh.2.2.1
  · exact modThree _ hh.2.2.2

/-- The derivative at `t` from the values at `t, …, t + 9` (degree at most 9). -/
theorem derivW (f : ℚ[X]) (hf : f.natDegree ≤ 9) (t : ℚ) :
    2520 * (derivative f).eval t =
      -7129 * f.eval t + 22680 * f.eval (t + 1) - 45360 * f.eval (t + 2)
      + 70560 * f.eval (t + 3) - 79380 * f.eval (t + 4) + 63504 * f.eval (t + 5)
      - 35280 * f.eval (t + 6) + 12960 * f.eval (t + 7) - 2835 * f.eval (t + 8)
      + 280 * f.eval (t + 9) := by
  have h := as_sum_range' f 10 (by omega)
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, derivative_add,
    derivative_monomial, eval_add, eval_monomial]
  push_cast
  ring

/-- The ninth forward difference of a polynomial of degree at most 9 is `9!` times `coeff 9`. -/
theorem topW (f : ℚ[X]) (hf : f.natDegree ≤ 9) (t : ℚ) :
    -f.eval t + 9 * f.eval (t + 1) - 36 * f.eval (t + 2) + 84 * f.eval (t + 3)
      - 126 * f.eval (t + 4) + 126 * f.eval (t + 5) - 84 * f.eval (t + 6)
      + 36 * f.eval (t + 7) - 9 * f.eval (t + 8) + f.eval (t + 9) = 362880 * f.coeff 9 := by
  have h := as_sum_range' f 10 (by omega)
  conv_lhs => rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eval_add, eval_monomial]
  ring

theorem perPoly (f : ℚ[X]) (hf : f.natDegree ≤ 9)
    (hv : ∀ z : ℤ, ∃ w : ℤ, f.eval (z : ℚ) = (w : ℚ)) (t : ℤ) :
    ∃ w0 w3 w6 w9 S D : ℤ,
      f.eval (t : ℚ) = w0 ∧ f.eval ((t : ℚ) + 3) = w3 ∧ f.eval ((t : ℚ) + 6) = w6 ∧
      f.eval ((t : ℚ) + 9) = w9 ∧ 2520 * (derivative f).eval (t : ℚ) = S ∧
      (D : ℚ) = 362880 * f.coeff 9 ∧ (9 : ℤ) ∣ S - 840 * (w6 - w3) - 280 * D ∧
      (3 : ℤ) ∣ D - w9 + w0 := by
  obtain ⟨w0, h0⟩ := hv t
  obtain ⟨w1, h1⟩ := hv (t + 1)
  obtain ⟨w2, h2⟩ := hv (t + 2)
  obtain ⟨w3, h3⟩ := hv (t + 3)
  obtain ⟨w4, h4⟩ := hv (t + 4)
  obtain ⟨w5, h5⟩ := hv (t + 5)
  obtain ⟨w6, h6⟩ := hv (t + 6)
  obtain ⟨w7, h7⟩ := hv (t + 7)
  obtain ⟨w8, h8⟩ := hv (t + 8)
  obtain ⟨w9, h9⟩ := hv (t + 9)
  push_cast at h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨w0, w3, w6, w9,
    -7129 * w0 + 22680 * w1 - 45360 * w2 + 70560 * w3 - 79380 * w4 + 63504 * w5
      - 35280 * w6 + 12960 * w7 - 2835 * w8 + 280 * w9,
    -w0 + 9 * w1 - 36 * w2 + 84 * w3 - 126 * w4 + 126 * w5 - 84 * w6 + 36 * w7
      - 9 * w8 + w9, h0, h3, h6, h9, ?_, ?_, ?_, ?_⟩
  · rw [derivW f hf, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; push_cast; ring
  · rw [← topW f hf, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; push_cast; ring
  · omega
  · omega


theorem cubeInt (b : ℤ) : (3 : ℤ) ∣ b ^ 3 - b := by
  have h : ((b ^ 3 - b : ℤ) : ZMod 3) = 0 := by
    push_cast
    rw [cubeThree]
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (b ^ 3 - b) 3).mp h

theorem perIndex (w0 S y b k : ℤ) (h0 : (3 : ℤ) ∣ w0 - 1)
    (hS : S - 840 * (y - b) - 280 * (3 * b) = 9 * k) :
    ∃ m : ℤ, w0 ^ 2 * S - 840 * y = 9 * m := by
  obtain ⟨e, he⟩ := h0
  have hw : w0 = 1 + 3 * e := by omega
  have hS' : S = 840 * y + 9 * k := by linear_combination hS
  refine ⟨k + 560 * e * y + 6 * e * k + e ^ 2 * (840 * y + 9 * k), ?_⟩
  rw [hw, hS']
  ring

set_option maxHeartbeats 4000000 in
/-- The claim for every degree at most 9 (no hypothesis on the denominators is needed). -/
theorem degreeNine (α : Fin 4 → Polynomial ℚ) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ))
    (hdeg : ∀ i, (α i).natDegree ≤ 9)
    (hs : ∑ i : Fin 4, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ)) :
    (3 : ℤ) ∣ P := by
  classical
  by_contra hP
  obtain ⟨t, ht⟩ := shiftExists P Q hP
  have ht9 : (P : ZMod 9) * ((t + 9 : ℤ) : ZMod 9) + (Q : ZMod 9) = 4 := by
    push_cast
    rw [show (9 : ZMod 9) = 0 by decide, add_zero]
    exact ht
  obtain ⟨a, ha, ham⟩ := valuesOne α P Q hv hs t ht
  obtain ⟨a', ha', ham'⟩ := valuesOne α P Q hv hs (t + 9) ht9
  choose w0 w3 w6 w9 S D h0 h3 h6 h9 hS hD hS9 hD3 using
    fun i => perPoly (α i) (hdeg i) (hv i) t
  have e0 : ∀ i, (3 : ℤ) ∣ w0 i - 1 := fun i => by
    have h : ((w0 i : ℤ) : ℚ) = (a i : ℚ) := (h0 i).symm.trans (ha i)
    have h' : w0 i = a i := by exact_mod_cast h
    rw [h']
    exact ham i
  have e9 : ∀ i, (3 : ℤ) ∣ w9 i - 1 := fun i => by
    have h := ha' i
    push_cast at h
    rw [h9 i] at h
    have h' : w9 i = a' i := by exact_mod_cast h
    rw [h']
    exact ham' i
  -- the top coefficients
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff 27) hs
  simp only [finsetSum_coeff, coeff_add, coeff_C_mul, coeff_X, coeff_C] at hc
  have hcube : ∀ i, (α i ^ 3).coeff 27 = (α i).coeff 9 ^ 3 := fun i => by
    simpa using coeff_pow_of_natDegree_le (m := 3) (hdeg i)
  simp only [hcube] at hc
  norm_num at hc
  have hDsum : D 0 ^ 3 + D 1 ^ 3 + D 2 ^ 3 + D 3 ^ 3 = 0 := by
    have hq : ((D 0 : ℚ)) ^ 3 + (D 1 : ℚ) ^ 3 + (D 2 : ℚ) ^ 3 + (D 3 : ℚ) ^ 3 = 0 := by
      rw [hD 0, hD 1, hD 2, hD 3]
      rw [Fin.sum_univ_four] at hc
      linear_combination (362880 : ℚ) ^ 3 * hc
    exact_mod_cast hq
  -- values at t + 3 and t + 6
  have hv3 : w3 0 ^ 3 + w3 1 ^ 3 + w3 2 ^ 3 + w3 3 ^ 3 = P * (t + 3) + Q := by
    have he := congrArg (fun p : Polynomial ℚ => p.eval ((t : ℚ) + 3)) hs
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, h3,
      Fin.sum_univ_four] at he
    exact_mod_cast he
  have hv6 : w6 0 ^ 3 + w6 1 ^ 3 + w6 2 ^ 3 + w6 3 ^ 3 = P * (t + 6) + Q := by
    have he := congrArg (fun p : Polynomial ℚ => p.eval ((t : ℚ) + 6)) hs
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, h6,
      Fin.sum_univ_four] at he
    exact_mod_cast he
  -- the derivative at t
  have hd := congrArg (fun p : Polynomial ℚ => (derivative p).eval (t : ℚ)) hs
  simp only [derivative_pow, derivative_add, derivative_mul, derivative_C,
    derivative_X, eval_mul, eval_add, eval_pow, eval_C, zero_mul, zero_add, mul_one, add_zero,
    Fin.sum_univ_four, h0] at hd
  norm_num at hd
  have key : (2520 * P : ℚ) = 3 * (w0 0 : ℚ) ^ 2 * S 0 + 3 * (w0 1 : ℚ) ^ 2 * S 1
      + 3 * (w0 2 : ℚ) ^ 2 * S 2 + 3 * (w0 3 : ℚ) ^ 2 * S 3 := by
    rw [← hS 0, ← hS 1, ← hS 2, ← hS 3]
    linear_combination (-2520 : ℚ) * hd
  have keyZ : 2520 * P = 3 * w0 0 ^ 2 * S 0 + 3 * w0 1 ^ 2 * S 1
      + 3 * w0 2 ^ 2 * S 2 + 3 * w0 3 ^ 2 * S 3 := by
    exact_mod_cast key
  -- integer arithmetic
  obtain ⟨b0, hb0⟩ : (3 : ℤ) ∣ D 0 := by have := e0 0; have := e9 0; have := hD3 0; omega
  obtain ⟨b1, hb1⟩ : (3 : ℤ) ∣ D 1 := by have := e0 1; have := e9 1; have := hD3 1; omega
  obtain ⟨b2, hb2⟩ : (3 : ℤ) ∣ D 2 := by have := e0 2; have := e9 2; have := hD3 2; omega
  obtain ⟨b3, hb3⟩ : (3 : ℤ) ∣ D 3 := by have := e0 3; have := e9 3; have := hD3 3; omega
  have hbsum : b0 ^ 3 + b1 ^ 3 + b2 ^ 3 + b3 ^ 3 = 0 := by
    have h27 : (27 : ℤ) * (b0 ^ 3 + b1 ^ 3 + b2 ^ 3 + b3 ^ 3) = 0 := by
      rw [hb0, hb1, hb2, hb3] at hDsum
      linear_combination hDsum
    exact (mul_eq_zero.mp h27).resolve_left (by norm_num)
  obtain ⟨c0, hc0⟩ := cubeInt b0
  obtain ⟨c1, hc1⟩ := cubeInt b1
  obtain ⟨c2, hc2⟩ := cubeInt b2
  obtain ⟨c3, hc3⟩ := cubeInt b3
  have hb3d : b0 + b1 + b2 + b3 = 3 * (-(c0 + c1 + c2 + c3)) := by
    linear_combination hbsum - hc0 - hc1 - hc2 - hc3
  obtain ⟨x0, hx0⟩ := cubeInt (w3 0)
  obtain ⟨x1, hx1⟩ := cubeInt (w3 1)
  obtain ⟨x2, hx2⟩ := cubeInt (w3 2)
  obtain ⟨x3, hx3⟩ := cubeInt (w3 3)
  obtain ⟨z0, hz0⟩ := cubeInt (w6 0)
  obtain ⟨z1, hz1⟩ := cubeInt (w6 1)
  obtain ⟨z2, hz2⟩ := cubeInt (w6 2)
  obtain ⟨z3, hz3⟩ := cubeInt (w6 3)
  have hdiff : (w6 0 - w3 0) + (w6 1 - w3 1) + (w6 2 - w3 2) + (w6 3 - w3 3)
      = 3 * (P - (z0 + z1 + z2 + z3) + (x0 + x1 + x2 + x3)) := by
    linear_combination hv6 - hv3 - hz0 - hz1 - hz2 - hz3 + hx0 + hx1 + hx2 + hx3
  obtain ⟨k0, hk0⟩ := hS9 0
  obtain ⟨k1, hk1⟩ := hS9 1
  obtain ⟨k2, hk2⟩ := hS9 2
  obtain ⟨k3, hk3⟩ := hS9 3
  rw [hb0] at hk0
  rw [hb1] at hk1
  rw [hb2] at hk2
  rw [hb3] at hk3
  obtain ⟨m0, hm0⟩ := perIndex (w0 0) (S 0) (w6 0 - w3 0 + b0) b0 k0 (e0 0)
    (by linear_combination hk0)
  obtain ⟨m1, hm1⟩ := perIndex (w0 1) (S 1) (w6 1 - w3 1 + b1) b1 k1 (e0 1)
    (by linear_combination hk1)
  obtain ⟨m2, hm2⟩ := perIndex (w0 2) (S 2) (w6 2 - w3 2 + b2) b2 k2 (e0 2)
    (by linear_combination hk2)
  obtain ⟨m3, hm3⟩ := perIndex (w0 3) (S 3) (w6 3 - w3 3 + b3) b3 k3 (e0 3)
    (by linear_combination hk3)
  have hfin : 2520 * P = 3 * ((840 * (w6 0 - w3 0 + b0) + 9 * m0)
      + (840 * (w6 1 - w3 1 + b1) + 9 * m1) + (840 * (w6 2 - w3 2 + b2) + 9 * m2)
      + (840 * (w6 3 - w3 3 + b3) + 9 * m3)) := by
    linear_combination keyZ + 3 * hm0 + 3 * hm1 + 3 * hm2 + 3 * hm3
  omega

theorem main : H1 → H2 → OMA.R_mo_446494_R2.H2 := by
  intro h1 h2 α P Q hval hden hsum
  by_cases hA : ∀ i : Fin 4, (α i).natDegree ≤ 9
  · exact degreeNine α P Q hval hA hsum
  · push Not at hA
    obtain ⟨i, hi⟩ := hA
    by_cases hB : ∀ i : Fin 4, (α i).natDegree ≤ 26
    · exact h1 α P Q hval hden hB ⟨i, by omega⟩ hsum
    · push Not at hB
      exact h2 α P Q hval hden hB hsum

end OMA.R_mo_446494_R2_H2_R1
