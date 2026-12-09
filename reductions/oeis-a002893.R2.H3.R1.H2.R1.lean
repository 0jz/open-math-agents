import OMAReductions.R_oeis_a002893_R2_H3_R1
import Mathlib

open Polynomial Finset

namespace A002893FiniteCertificates

/-- Every nontrivial factorization of a monic polynomial has an irreducible
factor of degree at most half the degree. A factor of degree d divides
X to the p^d minus X over the prime field. -/
private theorem irreducible_of_frobenius_coprime {p n : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 0 < n)
    (hcheck : ∀ d : ℕ, 0 < d → d ≤ n / 2 →
      IsCoprime f (X ^ (p ^ d) - X)) : Irreducible f := by
  have hf1 : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hdeg
    omega
  apply (hf.irreducible_iff_degree_lt hf1).2
  intro q hq hqd
  by_contra hnu
  have hq0 : q ≠ 0 := by
    intro he
    subst q
    exact hf.ne_zero (zero_dvd_iff.mp hqd)
  have hqPos : 0 < q.degree := degree_pos_of_not_isUnit_of_dvd_monic hf hnu hqd
  obtain ⟨g, hg, hgd⟩ := exists_irreducible_of_degree_pos hqPos
  have hqBound : q.natDegree ≤ n / 2 := by
    rw [← hdeg]
    exact natDegree_le_iff_degree_le.mpr hq
  have hgBound := (natDegree_le_of_dvd hgd hq0).trans hqBound
  have hgPos := hg.natDegree_pos
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcard : Nat.card (ZMod p) = p := by
    simp only [Nat.card_zmod]
  have hFrob : g ∣ (X ^ (p ^ g.natDegree) - X : (ZMod p)[X]) := by
    rw [← hcard]
    exact (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp (dvd_refl _)
  exact hg.not_isUnit ((hcheck g.natDegree hgPos hgBound).isUnit_of_dvd' (hgd.trans hqd) hFrob)

/-- A Bézout identity for a computed remainder is also one for the original
polynomial when the two have equal images in the quotient. -/
private theorem coprime_of_remainder {p : ℕ} {f a r : (ZMod p)[X]}
    (hm : AdjoinRoot.mk f a = AdjoinRoot.mk f r) (hc : IsCoprime f r) :
    IsCoprime f a := by
  have hd : f ∣ a - r := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, hm, sub_self])
  obtain ⟨q, hq⟩ := hd
  obtain ⟨u, v, hv⟩ := hc
  refine ⟨u - v * q, v, ?_⟩
  linear_combination hv + v * hq

private theorem mul_residue {p : ℕ} (f a b q r : (ZMod p)[X])
    (h : a * b = q * f + r) :
    AdjoinRoot.mk f a * AdjoinRoot.mk f b = AdjoinRoot.mk f r := by
  rw [← map_mul, h, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add]

private def sunCoefficient (n k : ℕ) : ℕ := (n.choose k) ^ 2 * (2 * k).choose k

private noncomputable def sunReverse (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C (sunCoefficient n (n - k) : ℤ) * X ^ k

private theorem sunReverse_coeff (n i : ℕ) :
    (sunReverse n).coeff i = if i ≤ n then (sunCoefficient n (n - i) : ℤ) else 0 := by
  classical
  simp [sunReverse, finsetSum_coeff, coeff_X_pow, Finset.mem_range]

private theorem sunReverse_degree (n : ℕ) : (sunReverse n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · simp [sunReverse_coeff, hi.not_ge]
  · simp [sunReverse_coeff, sunCoefficient]

private theorem sunReverse_monic (n : ℕ) : (sunReverse n).Monic := by
  simp [Monic, leadingCoeff, sunReverse_degree, sunReverse_coeff, sunCoefficient]

private theorem irreducible_from_reverse (n : ℕ) (hZ : Irreducible (sunReverse n)) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  have hQ : Irreducible ((sunReverse n).map (Int.castRingHom Rat)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (sunReverse_monic n).isPrimitive).mp hZ
  change Irreducible (∑ k ∈ range (n + 1), C (sunCoefficient n k : Rat) * X ^ k)
  apply OMA.R_oeis_a002893_R2.PrimePower.irreducible_of_reciprocal n (sunCoefficient n)
  · simp [sunCoefficient]
  · have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    simpa [sunCoefficient] using hpos.ne'
  · have reindex :
        (∑ k ∈ range (n + 1), C (sunCoefficient n k : Rat) * X ^ (n - k)) =
          ∑ k ∈ range (n + 1), C (sunCoefficient n (n - k) : Rat) * X ^ k := by
      rw [← sum_range_reflect (fun k => C (sunCoefficient n k : Rat) * X ^ (n - k)) (n + 1)]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      congr 2
      omega
    rw [reindex]
    simpa [sunReverse, Polynomial.map_sum] using hQ

end A002893FiniteCertificates

namespace A002893FiniteCertificates.Degree15

local instance : Fact (Nat.Prime 61) := ⟨by decide⟩

private noncomputable def f : (ZMod 61)[X] :=
  10 + 35 * X + 47 * X ^ 2 + 10 * X ^ 3 + 50 * X ^ 4 + 14 * X ^ 5 + 27 * X ^ 6 + 15 * X ^ 7 + 4 * X ^ 8 + 20 * X ^ 9 + 43 * X ^ 10 + 3 * X ^ 11 + 3 * X ^ 12 + 26 * X ^ 13 + 23 * X ^ 14 + X ^ 15

private noncomputable def r1 : (ZMod 61)[X] :=
  19 + 20 * X + 7 * X ^ 2 + 30 * X ^ 3 + 29 * X ^ 4 + 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 8 * X ^ 8 + 9 * X ^ 9 + 6 * X ^ 10 + X ^ 11 + 49 * X ^ 12 + 10 * X ^ 13 + 19 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step1 :
    (AdjoinRoot.mk f X) ^ 61 = AdjoinRoot.mk f r1 := by
  have h1 : (AdjoinRoot.mk f X) ^ 1 = AdjoinRoot.mk f X := pow_one _
  let t2 : (ZMod 61)[X] := X ^ 2
  have h2 : (AdjoinRoot.mk f X) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f X X (0) t2 (by
      dsimp only [f, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 61)[X] := X ^ 3
  have h3 : (AdjoinRoot.mk f X) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 X (0) t3 (by
      dsimp only [f, t2, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 61)[X] := X ^ 6
  have h6 : (AdjoinRoot.mk f X) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (0) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 61)[X] := X ^ 7
  have h7 : (AdjoinRoot.mk f X) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 X (0) t7 (by
      dsimp only [f, t6, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 61)[X] := X ^ 14
  have h14 : (AdjoinRoot.mk f X) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (0) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t15 : (ZMod 61)[X] := 51 + 26 * X + 14 * X ^ 2 + 51 * X ^ 3 + 11 * X ^ 4 + 47 * X ^ 5 + 34 * X ^ 6 + 46 * X ^ 7 + 57 * X ^ 8 + 41 * X ^ 9 + 18 * X ^ 10 + 58 * X ^ 11 + 58 * X ^ 12 + 35 * X ^ 13 + 38 * X ^ 14
  have h15 : (AdjoinRoot.mk f X) ^ 15 = AdjoinRoot.mk f t15 := by
    rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, h14, h1]
    exact mul_residue f t14 X (1) t15 (by
      dsimp only [f, t14, t15]
      ring_nf <;> reduce_mod_char <;> ring)
  let t30 : (ZMod 61)[X] := 32 + 46 * X + 13 * X ^ 2 + 3 * X ^ 3 + 60 * X ^ 4 + 55 * X ^ 5 + 8 * X ^ 6 + 8 * X ^ 7 + 7 * X ^ 8 + X ^ 9 + 51 * X ^ 11 + 45 * X ^ 12 + 47 * X ^ 13 + 12 * X ^ 14
  have h30 : (AdjoinRoot.mk f X) ^ 30 = AdjoinRoot.mk f t30 := by
    rw [show (30 : ℕ) = 15 + 15 by decide, pow_add, h15]
    exact mul_residue f t15 t15 (19 + 5 * X + 23 * X ^ 2 + 6 * X ^ 4 + 11 * X ^ 5 + 13 * X ^ 6 + 4 * X ^ 7 + 36 * X ^ 8 + 34 * X ^ 9 + 2 * X ^ 10 + 29 * X ^ 11 + 9 * X ^ 12 + 41 * X ^ 13) t30 (by
      dsimp only [f, t15, t30]
      ring_nf <;> reduce_mod_char <;> ring)
  let t60 : (ZMod 61)[X] := 45 + 58 * X + 11 * X ^ 2 + 56 * X ^ 3 + 13 * X ^ 4 + 29 * X ^ 5 + 4 * X ^ 6 + 37 * X ^ 7 + 32 * X ^ 8 + 28 * X ^ 9 + 38 * X ^ 10 + 25 * X ^ 11 + 46 * X ^ 12 + 18 * X ^ 13 + 53 * X ^ 14
  have h60 : (AdjoinRoot.mk f X) ^ 60 = AdjoinRoot.mk f t60 := by
    rw [show (60 : ℕ) = 30 + 30 by decide, pow_add, h30]
    exact mul_residue f t30 t30 (43 + 10 * X + 20 * X ^ 2 + 22 * X ^ 3 + 19 * X ^ 4 + 11 * X ^ 5 + 41 * X ^ 6 + 15 * X ^ 7 + 12 * X ^ 8 + 28 * X ^ 9 + 51 * X ^ 10 + X ^ 11 + 12 * X ^ 12 + 22 * X ^ 13) t60 (by
      dsimp only [f, t30, t60]
      ring_nf <;> reduce_mod_char <;> ring)
  have h61 : (AdjoinRoot.mk f X) ^ 61 = AdjoinRoot.mk f r1 := by
    rw [show (61 : ℕ) = 60 + 1 by decide, pow_add, h60, h1]
    exact mul_residue f t60 X (53) r1 (by
      dsimp only [f, t60, r1]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob1 :
    AdjoinRoot.mk f (X ^ (61 ^ 1)) = AdjoinRoot.mk f r1 := by
  simpa only [pow_one, map_pow] using step1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime1 : IsCoprime f (X ^ (61 ^ 1) - X) := by
  refine coprime_of_remainder (r := r1 - X) ?_ ?_
  · simp only [map_sub, frob1]
  · refine ⟨10 + 13 * X + 44 * X ^ 2 + 46 * X ^ 3 + 19 * X ^ 4 + 54 * X ^ 5 + 49 * X ^ 6 + 37 * X ^ 7 + 20 * X ^ 8 + 39 * X ^ 9 + 10 * X ^ 10 + 27 * X ^ 11 + 60 * X ^ 12 + 60 * X ^ 13, 59 + 57 * X + 26 * X ^ 2 + 35 * X ^ 3 + 17 * X ^ 4 + 21 * X ^ 5 + 8 * X ^ 6 + 29 * X ^ 7 + X ^ 8 + 31 * X ^ 9 + 10 * X ^ 10 + 45 * X ^ 11 + 38 * X ^ 12 + 45 * X ^ 13 + 45 * X ^ 14, ?_⟩
    dsimp only [f, r1]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r2 : (ZMod 61)[X] :=
  41 + 21 * X + 19 * X ^ 3 + 52 * X ^ 4 + 54 * X ^ 5 + 48 * X ^ 6 + 41 * X ^ 7 + 50 * X ^ 8 + 56 * X ^ 9 + X ^ 10 + 26 * X ^ 11 + 53 * X ^ 12 + 5 * X ^ 13 + 39 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step2 :
    (AdjoinRoot.mk f r1) ^ 61 = AdjoinRoot.mk f r2 := by
  have h1 : (AdjoinRoot.mk f r1) ^ 1 = AdjoinRoot.mk f r1 := pow_one _
  let t2 : (ZMod 61)[X] := 46 + 55 * X + X ^ 2 + 56 * X ^ 3 + 22 * X ^ 4 + 30 * X ^ 5 + 45 * X ^ 6 + X ^ 7 + 30 * X ^ 8 + 19 * X ^ 9 + 15 * X ^ 10 + 56 * X ^ 11 + 34 * X ^ 12 + 14 * X ^ 13 + 49 * X ^ 14
  have h2 : (AdjoinRoot.mk f r1) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r1 r1 (1 + 6 * X + 53 * X ^ 2 + X ^ 3 + 12 * X ^ 4 + 17 * X ^ 5 + 60 * X ^ 6 + 41 * X ^ 7 + X ^ 8 + 18 * X ^ 9 + 53 * X ^ 10 + 40 * X ^ 11 + 7 * X ^ 12 + 56 * X ^ 13) t2 (by
      dsimp only [f, r1, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 61)[X] := 35 + 56 * X + 10 * X ^ 2 + 19 * X ^ 3 + 33 * X ^ 4 + 34 * X ^ 5 + 22 * X ^ 6 + 30 * X ^ 7 + 8 * X ^ 8 + 44 * X ^ 9 + 49 * X ^ 10 + 28 * X ^ 11 + 27 * X ^ 12 + 29 * X ^ 13 + 51 * X ^ 14
  have h3 : (AdjoinRoot.mk f r1) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r1 (29 + 4 * X + 5 * X ^ 2 + 53 * X ^ 3 + 55 * X ^ 4 + 56 * X ^ 5 + 21 * X ^ 6 + 44 * X ^ 7 + 34 * X ^ 8 + 35 * X ^ 9 + 54 * X ^ 10 + 8 * X ^ 11 + 22 * X ^ 12 + 16 * X ^ 13) t3 (by
      dsimp only [f, t2, r1, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 61)[X] := 30 + 31 * X + 60 * X ^ 2 + 58 * X ^ 3 + 3 * X ^ 4 + 56 * X ^ 5 + 14 * X ^ 6 + 43 * X ^ 7 + 58 * X ^ 8 + 41 * X ^ 9 + 2 * X ^ 10 + 33 * X ^ 11 + 46 * X ^ 12 + 11 * X ^ 13 + 52 * X ^ 14
  have h6 : (AdjoinRoot.mk f r1) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (28 + 53 * X + 30 * X ^ 2 + 34 * X ^ 3 + 31 * X ^ 4 + 7 * X ^ 5 + 40 * X ^ 6 + 14 * X ^ 7 + 50 * X ^ 8 + 48 * X ^ 9 + 13 * X ^ 10 + 13 * X ^ 11 + 48 * X ^ 12 + 39 * X ^ 13) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 61)[X] := 27 + 49 * X + X ^ 2 + 58 * X ^ 3 + 38 * X ^ 5 + 13 * X ^ 6 + 14 * X ^ 7 + 16 * X ^ 8 + 47 * X ^ 9 + 35 * X ^ 10 + 32 * X ^ 11 + 44 * X ^ 12 + 40 * X ^ 13 + 13 * X ^ 14
  have h7 : (AdjoinRoot.mk f r1) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r1 (36 + 49 * X + 27 * X ^ 2 + 18 * X ^ 3 + 59 * X ^ 4 + 22 * X ^ 5 + 34 * X ^ 6 + 43 * X ^ 7 + 24 * X ^ 8 + 57 * X ^ 9 + 13 * X ^ 10 + 60 * X ^ 11 + 26 * X ^ 12 + 12 * X ^ 13) t7 (by
      dsimp only [f, t6, r1, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 61)[X] := 41 + 8 * X + 17 * X ^ 2 + 8 * X ^ 3 + 28 * X ^ 4 + 17 * X ^ 5 + 4 * X ^ 6 + 55 * X ^ 7 + 52 * X ^ 8 + 22 * X ^ 9 + 11 * X ^ 10 + 3 * X ^ 11 + 41 * X ^ 12 + 56 * X ^ 13 + 30 * X ^ 14
  have h14 : (AdjoinRoot.mk f r1) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (20 + 23 * X + 51 * X ^ 2 + 40 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 5 + 42 * X ^ 6 + 14 * X ^ 7 + 32 * X ^ 8 + 48 * X ^ 9 + 5 * X ^ 10 + 25 * X ^ 11 + 20 * X ^ 12 + 47 * X ^ 13) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t15 : (ZMod 61)[X] := 53 + 33 * X + 40 * X ^ 2 + 25 * X ^ 3 + 60 * X ^ 4 + 60 * X ^ 5 + 8 * X ^ 6 + 52 * X ^ 7 + 29 * X ^ 8 + 34 * X ^ 9 + 56 * X ^ 10 + 35 * X ^ 11 + 19 * X ^ 12 + 47 * X ^ 13 + 17 * X ^ 14
  have h15 : (AdjoinRoot.mk f r1) ^ 15 = AdjoinRoot.mk f t15 := by
    rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, h14, h1]
    exact mul_residue f t14 r1 (36 + 35 * X + 7 * X ^ 2 + 54 * X ^ 3 + 19 * X ^ 4 + 6 * X ^ 5 + 57 * X ^ 6 + 23 * X ^ 7 + 37 * X ^ 8 + 34 * X ^ 9 + 29 * X ^ 10 + 56 * X ^ 11 + 27 * X ^ 12 + 21 * X ^ 13) t15 (by
      dsimp only [f, t14, r1, t15]
      ring_nf <;> reduce_mod_char <;> ring)
  let t30 : (ZMod 61)[X] := 6 + 40 * X + 47 * X ^ 2 + 49 * X ^ 3 + 56 * X ^ 4 + 48 * X ^ 5 + 51 * X ^ 6 + 18 * X ^ 7 + 7 * X ^ 8 + 38 * X ^ 9 + 52 * X ^ 10 + 55 * X ^ 11 + 21 * X ^ 12 + 52 * X ^ 13 + 55 * X ^ 14
  have h30 : (AdjoinRoot.mk f r1) ^ 30 = AdjoinRoot.mk f t30 := by
    rw [show (30 : ℕ) = 15 + 15 by decide, pow_add, h15]
    exact mul_residue f t15 t15 (18 + 51 * X + 15 * X ^ 2 + 37 * X ^ 3 + 41 * X ^ 4 + 29 * X ^ 5 + 4 * X ^ 6 + 15 * X ^ 7 + 2 * X ^ 8 + 23 * X ^ 9 + 42 * X ^ 10 + 21 * X ^ 11 + 14 * X ^ 12 + 45 * X ^ 13) t30 (by
      dsimp only [f, t15, t30]
      ring_nf <;> reduce_mod_char <;> ring)
  let t60 : (ZMod 61)[X] := 36 + 60 * X + 33 * X ^ 2 + 11 * X ^ 3 + 33 * X ^ 4 + 4 * X ^ 5 + 32 * X ^ 6 + 49 * X ^ 7 + 11 * X ^ 9 + 27 * X ^ 10 + 51 * X ^ 11 + 11 * X ^ 12 + 41 * X ^ 13 + 11 * X ^ 14
  have h60 : (AdjoinRoot.mk f r1) ^ 60 = AdjoinRoot.mk f t60 := by
    rw [show (60 : ℕ) = 30 + 30 by decide, pow_add, h30]
    exact mul_residue f t30 t30 (42 * X + 60 * X ^ 2 + 8 * X ^ 3 + 32 * X ^ 4 + 46 * X ^ 5 + 24 * X ^ 6 + 56 * X ^ 7 + 6 * X ^ 8 + 4 * X ^ 9 + 34 * X ^ 10 + 20 * X ^ 11 + 12 * X ^ 12 + 36 * X ^ 13) t60 (by
      dsimp only [f, t30, t60]
      ring_nf <;> reduce_mod_char <;> ring)
  have h61 : (AdjoinRoot.mk f r1) ^ 61 = AdjoinRoot.mk f r2 := by
    rw [show (61 : ℕ) = 60 + 1 by decide, pow_add, h60, h1]
    exact mul_residue f t60 r1 (46 + 29 * X + 10 * X ^ 3 + 32 * X ^ 4 + 34 * X ^ 5 + 25 * X ^ 6 + 4 * X ^ 7 + 46 * X ^ 8 + 10 * X ^ 9 + 21 * X ^ 10 + 11 * X ^ 11 + 47 * X ^ 12 + 26 * X ^ 13) r2 (by
      dsimp only [f, t60, r1, r2]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob2 :
    AdjoinRoot.mk f (X ^ (61 ^ 2)) = AdjoinRoot.mk f r2 := by
  change AdjoinRoot.mk f (X ^ (61 ^ (1 + 1))) = _
  rw [show (61 ^ (1 + 1) : ℕ) = 61 ^ 1 * 61 by exact pow_succ _ _,
    pow_mul, map_pow, frob1, step2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime2 : IsCoprime f (X ^ (61 ^ 2) - X) := by
  refine coprime_of_remainder (r := r2 - X) ?_ ?_
  · simp only [map_sub, frob2]
  · refine ⟨40 + 7 * X ^ 2 + 37 * X ^ 3 + 39 * X ^ 4 + 23 * X ^ 5 + 55 * X ^ 6 + 54 * X ^ 7 + 34 * X ^ 8 + 30 * X ^ 9 + X ^ 10 + 55 * X ^ 11 + 2 * X ^ 12 + 42 * X ^ 13, 23 + 32 * X + 38 * X ^ 2 + 13 * X ^ 3 + 5 * X ^ 4 + 43 * X ^ 5 + 48 * X ^ 6 + 9 * X ^ 7 + 13 * X ^ 8 + 35 * X ^ 9 + 5 * X ^ 10 + 23 * X ^ 11 + 24 * X ^ 12 + 22 * X ^ 13 + 13 * X ^ 14, ?_⟩
    dsimp only [f, r2]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r3 : (ZMod 61)[X] :=
  37 + 7 * X + 23 * X ^ 2 + 22 * X ^ 3 + 6 * X ^ 4 + 23 * X ^ 5 + 34 * X ^ 7 + 6 * X ^ 8 + 28 * X ^ 9 + 24 * X ^ 10 + 46 * X ^ 11 + 49 * X ^ 12 + 13 * X ^ 13 + 19 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step3 :
    (AdjoinRoot.mk f r2) ^ 61 = AdjoinRoot.mk f r3 := by
  have h1 : (AdjoinRoot.mk f r2) ^ 1 = AdjoinRoot.mk f r2 := pow_one _
  let t2 : (ZMod 61)[X] := 42 + 6 * X + 15 * X ^ 2 + 24 * X ^ 3 + 28 * X ^ 4 + 34 * X ^ 5 + 41 * X ^ 6 + 5 * X ^ 7 + 23 * X ^ 8 + 29 * X ^ 9 + 52 * X ^ 10 + 12 * X ^ 11 + 53 * X ^ 12 + 2 * X ^ 13 + 19 * X ^ 14
  have h2 : (AdjoinRoot.mk f r2) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r2 r2 (48 + 28 * X + 24 * X ^ 2 + 24 * X ^ 3 + 2 * X ^ 4 + 14 * X ^ 5 + 25 * X ^ 6 + 10 * X ^ 7 + 24 * X ^ 8 + 28 * X ^ 9 + 18 * X ^ 10 + 9 * X ^ 11 + 55 * X ^ 12 + 57 * X ^ 13) t2 (by
      dsimp only [f, r2, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 61)[X] := 28 + X + 25 * X ^ 2 + 35 * X ^ 3 + 50 * X ^ 4 + 26 * X ^ 5 + 53 * X ^ 6 + 2 * X ^ 7 + 34 * X ^ 8 + 17 * X ^ 9 + 34 * X ^ 10 + 16 * X ^ 11 + 60 * X ^ 12 + 5 * X ^ 13 + 18 * X ^ 14
  have h3 : (AdjoinRoot.mk f r2) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r2 (23 + 20 * X + 46 * X ^ 2 + 38 * X ^ 3 + 40 * X ^ 4 + 28 * X ^ 5 + 27 * X ^ 6 + 55 * X ^ 7 + 57 * X ^ 8 + 3 * X ^ 9 + 28 * X ^ 10 + 33 * X ^ 11 + 27 * X ^ 12 + 9 * X ^ 13) t3 (by
      dsimp only [f, t2, r2, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 61)[X] := 36 + 41 * X + 38 * X ^ 2 + 9 * X ^ 3 + 25 * X ^ 4 + 16 * X ^ 5 + 21 * X ^ 6 + 34 * X ^ 7 + 7 * X ^ 8 + 31 * X ^ 9 + 27 * X ^ 10 + 14 * X ^ 11 + 31 * X ^ 12 + 28 * X ^ 13 + 49 * X ^ 14
  have h6 : (AdjoinRoot.mk f r2) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (26 + 2 * X + X ^ 2 + 27 * X ^ 3 + 6 * X ^ 4 + 30 * X ^ 5 + 56 * X ^ 6 + 60 * X ^ 7 + 56 * X ^ 8 + 24 * X ^ 9 + 34 * X ^ 10 + 38 * X ^ 11 + 48 * X ^ 12 + 19 * X ^ 13) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 61)[X] := 24 + 59 * X + 54 * X ^ 2 + 25 * X ^ 3 + 37 * X ^ 4 + 25 * X ^ 5 + 35 * X ^ 6 + 26 * X ^ 7 + 21 * X ^ 8 + 3 * X ^ 9 + 11 * X ^ 10 + 58 * X ^ 11 + 23 * X ^ 12 + 3 * X ^ 13 + 7 * X ^ 14
  have h7 : (AdjoinRoot.mk f r2) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r2 (11 + 59 * X + 21 * X ^ 2 + 16 * X ^ 3 + 47 * X ^ 4 + 6 * X ^ 5 + 12 * X ^ 6 + 32 * X ^ 7 + 6 * X ^ 8 + 14 * X ^ 9 + 37 * X ^ 10 + 30 * X ^ 11 + 23 * X ^ 12 + 20 * X ^ 13) t7 (by
      dsimp only [f, t6, r2, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 61)[X] := 56 + 22 * X + 14 * X ^ 2 + 23 * X ^ 3 + 8 * X ^ 4 + 54 * X ^ 5 + 44 * X ^ 6 + X ^ 7 + 18 * X ^ 8 + 20 * X ^ 9 + 25 * X ^ 10 + 58 * X ^ 11 + 55 * X ^ 12 + 55 * X ^ 13 + 20 * X ^ 14
  have h14 : (AdjoinRoot.mk f r2) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (52 + 38 * X + 15 * X ^ 2 + 57 * X ^ 3 + 49 * X ^ 4 + 43 * X ^ 5 + 13 * X ^ 6 + 57 * X ^ 7 + 55 * X ^ 8 + 7 * X ^ 9 + 56 * X ^ 10 + 39 * X ^ 11 + 13 * X ^ 12 + 49 * X ^ 13) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t15 : (ZMod 61)[X] := 32 + 42 * X + 34 * X ^ 2 + 45 * X ^ 3 + 44 * X ^ 4 + 10 * X ^ 5 + 16 * X ^ 6 + 44 * X ^ 7 + 45 * X ^ 8 + 54 * X ^ 9 + 30 * X ^ 10 + 57 * X ^ 11 + 4 * X ^ 12 + X ^ 13 + 47 * X ^ 14
  have h15 : (AdjoinRoot.mk f r2) ^ 15 = AdjoinRoot.mk f t15 := by
    rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, h14, h1]
    exact mul_residue f t14 r2 (19 + 9 * X + 16 * X ^ 2 + 29 * X ^ 3 + 7 * X ^ 4 + 54 * X ^ 5 + 5 * X ^ 6 + 5 * X ^ 7 + 36 * X ^ 8 + 35 * X ^ 9 + 33 * X ^ 10 + 23 * X ^ 11 + 43 * X ^ 12 + 48 * X ^ 13) t15 (by
      dsimp only [f, t14, r2, t15]
      ring_nf <;> reduce_mod_char <;> ring)
  let t30 : (ZMod 61)[X] := 29 + 55 * X + 3 * X ^ 2 + 3 * X ^ 3 + 20 * X ^ 4 + 47 * X ^ 5 + 6 * X ^ 6 + 11 * X ^ 7 + 56 * X ^ 9 + 58 * X ^ 10 + 24 * X ^ 11 + 11 * X ^ 12 + 58 * X ^ 13
  have h30 : (AdjoinRoot.mk f r2) ^ 30 = AdjoinRoot.mk f t30 := by
    rw [show (30 : ℕ) = 15 + 15 by decide, pow_add, h15]
    exact mul_residue f t15 t15 (8 + 34 * X + 48 * X ^ 2 + 24 * X ^ 3 + 48 * X ^ 4 + 48 * X ^ 5 + 40 * X ^ 6 + 34 * X ^ 7 + 18 * X ^ 8 + 37 * X ^ 9 + 13 * X ^ 10 + 57 * X ^ 11 + 39 * X ^ 12 + 13 * X ^ 13) t30 (by
      dsimp only [f, t15, t30]
      ring_nf <;> reduce_mod_char <;> ring)
  let t60 : (ZMod 61)[X] := 58 + 31 * X + 21 * X ^ 2 + 54 * X ^ 3 + 17 * X ^ 4 + 12 * X ^ 5 + 16 * X ^ 6 + 33 * X ^ 7 + 50 * X ^ 8 + 42 * X ^ 9 + 54 * X ^ 10 + X ^ 11 + 17 * X ^ 12 + 9 * X ^ 13 + 55 * X ^ 14
  have h60 : (AdjoinRoot.mk f r2) ^ 60 = AdjoinRoot.mk f t60 := by
    rw [show (60 : ℕ) = 30 + 30 by decide, pow_add, h30]
    exact mul_residue f t30 t30 (60 + 51 * X + 22 * X ^ 2 + 16 * X ^ 3 + 16 * X ^ 4 + X ^ 5 + 3 * X ^ 6 + 41 * X ^ 7 + 17 * X ^ 8 + 44 * X ^ 9 + 32 * X ^ 10 + 9 * X ^ 11) t60 (by
      dsimp only [f, t30, t60]
      ring_nf <;> reduce_mod_char <;> ring)
  have h61 : (AdjoinRoot.mk f r2) ^ 61 = AdjoinRoot.mk f r3 := by
    rw [show (61 : ℕ) = 60 + 1 by decide, pow_add, h60, h1]
    exact mul_residue f t60 r2 (45 + 48 * X + 50 * X ^ 2 + 56 * X ^ 3 + 22 * X ^ 4 + 44 * X ^ 5 + 39 * X ^ 6 + 54 * X ^ 7 + 17 * X ^ 8 + 4 * X ^ 9 + 10 * X ^ 10 + 50 * X ^ 11 + 30 * X ^ 12 + 10 * X ^ 13) r3 (by
      dsimp only [f, t60, r2, r3]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob3 :
    AdjoinRoot.mk f (X ^ (61 ^ 3)) = AdjoinRoot.mk f r3 := by
  change AdjoinRoot.mk f (X ^ (61 ^ (2 + 1))) = _
  rw [show (61 ^ (2 + 1) : ℕ) = 61 ^ 2 * 61 by exact pow_succ _ _,
    pow_mul, map_pow, frob2, step3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime3 : IsCoprime f (X ^ (61 ^ 3) - X) := by
  refine coprime_of_remainder (r := r3 - X) ?_ ?_
  · simp only [map_sub, frob3]
  · refine ⟨5 + 26 * X + 58 * X ^ 2 + 22 * X ^ 3 + 39 * X ^ 4 + 55 * X ^ 5 + 48 * X ^ 6 + 15 * X ^ 7 + 4 * X ^ 8 + 30 * X ^ 9 + 24 * X ^ 10 + 57 * X ^ 11 + 34 * X ^ 12 + 15 * X ^ 13, 30 + 18 * X + 6 * X ^ 2 + 10 * X ^ 3 + 7 * X ^ 4 + 28 * X ^ 5 + 3 * X ^ 6 + 31 * X ^ 7 + X ^ 8 + 36 * X ^ 9 + 6 * X ^ 10 + 59 * X ^ 11 + 13 * X ^ 12 + 47 * X ^ 13 + 57 * X ^ 14, ?_⟩
    dsimp only [f, r3]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r4 : (ZMod 61)[X] :=
  16 + 32 * X + 4 * X ^ 2 + 25 * X ^ 3 + 23 * X ^ 4 + 37 * X ^ 5 + 55 * X ^ 6 + 20 * X ^ 7 + 36 * X ^ 8 + 30 * X ^ 9 + 36 * X ^ 10 + 14 * X ^ 11 + 50 * X ^ 12 + 53 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step4 :
    (AdjoinRoot.mk f r3) ^ 61 = AdjoinRoot.mk f r4 := by
  have h1 : (AdjoinRoot.mk f r3) ^ 1 = AdjoinRoot.mk f r3 := pow_one _
  let t2 : (ZMod 61)[X] := 47 + 43 * X + 25 * X ^ 2 + 18 * X ^ 3 + 46 * X ^ 4 + 36 * X ^ 5 + 55 * X ^ 6 + 3 * X ^ 7 + 17 * X ^ 8 + 24 * X ^ 9 + 47 * X ^ 10 + 35 * X ^ 11 + 14 * X ^ 12 + 34 * X ^ 13 + 24 * X ^ 14
  have h2 : (AdjoinRoot.mk f r3) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r3 r3 (59 + 24 * X + 37 * X ^ 2 + 20 * X ^ 3 + 12 * X ^ 4 + 47 * X ^ 5 + 39 * X ^ 6 + 14 * X ^ 7 + 16 * X ^ 8 + 22 * X ^ 9 + 45 * X ^ 10 + 49 * X ^ 11 + 60 * X ^ 12 + 56 * X ^ 13) t2 (by
      dsimp only [f, r3, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 61)[X] := 5 + 47 * X + 49 * X ^ 2 + 27 * X ^ 3 + 17 * X ^ 4 + 25 * X ^ 5 + 23 * X ^ 6 + 32 * X ^ 7 + 50 * X ^ 8 + 33 * X ^ 9 + 28 * X ^ 10 + 47 * X ^ 11 + 8 * X ^ 12 + 31 * X ^ 13 + 49 * X ^ 14
  have h3 : (AdjoinRoot.mk f r3) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r3 (27 + 44 * X + 12 * X ^ 2 + 14 * X ^ 3 + 16 * X ^ 4 + 26 * X ^ 5 + 50 * X ^ 6 + 9 * X ^ 7 + 20 * X ^ 8 + 31 * X ^ 9 + 22 * X ^ 10 + 49 * X ^ 11 + 47 * X ^ 12 + 29 * X ^ 13) t3 (by
      dsimp only [f, t2, r3, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 61)[X] := 52 + 8 * X + 43 * X ^ 2 + 49 * X ^ 3 + 15 * X ^ 4 + 50 * X ^ 5 + 50 * X ^ 6 + 5 * X ^ 7 + 15 * X ^ 8 + 17 * X ^ 9 + 21 * X ^ 10 + 43 * X ^ 11 + 39 * X ^ 12 + 20 * X ^ 13 + 18 * X ^ 14
  have h6 : (AdjoinRoot.mk f r3) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (40 + 16 * X + 46 * X ^ 2 + 54 * X ^ 3 + 59 * X ^ 4 + 40 * X ^ 5 + 39 * X ^ 6 + 44 * X ^ 7 + 40 * X ^ 8 + 24 * X ^ 9 + 55 * X ^ 10 + 33 * X ^ 11 + 31 * X ^ 12 + 22 * X ^ 13) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 61)[X] := 39 + 7 * X + 11 * X ^ 2 + 40 * X ^ 3 + 34 * X ^ 4 + 30 * X ^ 5 + 17 * X ^ 6 + 31 * X ^ 7 + 49 * X ^ 8 + 42 * X ^ 9 + 29 * X ^ 10 + 17 * X ^ 11 + 47 * X ^ 12 + 8 * X ^ 13 + 13 * X ^ 14
  have h7 : (AdjoinRoot.mk f r3) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r3 (36 + 43 * X + 55 * X ^ 2 + 56 * X ^ 3 + 8 * X ^ 4 + 59 * X ^ 5 + 20 * X ^ 6 + 42 * X ^ 7 + 33 * X ^ 8 + 29 * X ^ 9 + 60 * X ^ 10 + 28 * X ^ 11 + 7 * X ^ 12 + 37 * X ^ 13) t7 (by
      dsimp only [f, t6, r3, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 61)[X] := 27 + 53 * X + 56 * X ^ 2 + 42 * X ^ 3 + 50 * X ^ 4 + X ^ 5 + 11 * X ^ 6 + 21 * X ^ 7 + 53 * X ^ 8 + 53 * X ^ 9 + 54 * X ^ 10 + 37 * X ^ 11 + 16 * X ^ 12 + 34 * X ^ 13 + 26 * X ^ 14
  have h14 : (AdjoinRoot.mk f r3) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (3 + 51 * X + 45 * X ^ 2 + 45 * X ^ 3 + 58 * X ^ 4 + 29 * X ^ 5 + 8 * X ^ 6 + 10 * X ^ 7 + 7 * X ^ 8 + 34 * X ^ 9 + 28 * X ^ 10 + 13 * X ^ 11 + 42 * X ^ 12 + 47 * X ^ 13) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t15 : (ZMod 61)[X] := 53 + 34 * X + 18 * X ^ 2 + 57 * X ^ 3 + 57 * X ^ 4 + 43 * X ^ 5 + 51 * X ^ 7 + 15 * X ^ 8 + 44 * X ^ 9 + 47 * X ^ 10 + 49 * X ^ 11 + 51 * X ^ 12 + 9 * X ^ 13 + 46 * X ^ 14
  have h15 : (AdjoinRoot.mk f r3) ^ 15 = AdjoinRoot.mk f t15 := by
    rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, h14, h1]
    exact mul_residue f t14 r3 (58 + 33 * X + 8 * X ^ 2 + X ^ 3 + 33 * X ^ 4 + 53 * X ^ 5 + 9 * X ^ 6 + 24 * X ^ 7 + 10 * X ^ 8 + 54 * X ^ 9 + 47 * X ^ 10 + 35 * X ^ 11 + 53 * X ^ 12 + 6 * X ^ 13) t15 (by
      dsimp only [f, t14, r3, t15]
      ring_nf <;> reduce_mod_char <;> ring)
  let t30 : (ZMod 61)[X] := 51 + 8 * X + 17 * X ^ 2 + 54 * X ^ 3 + 54 * X ^ 4 + 35 * X ^ 5 + 11 * X ^ 6 + 21 * X ^ 7 + 9 * X ^ 8 + 29 * X ^ 9 + 45 * X ^ 10 + 50 * X ^ 11 + 31 * X ^ 12 + 59 * X ^ 13 + 19 * X ^ 14
  have h30 : (AdjoinRoot.mk f r3) ^ 30 = AdjoinRoot.mk f t30 := by
    rw [show (30 : ℕ) = 15 + 15 by decide, pow_add, h15]
    exact mul_residue f t15 t15 (44 + 47 * X + 31 * X ^ 2 + 55 * X ^ 3 + 11 * X ^ 4 + 24 * X ^ 5 + 41 * X ^ 6 + 46 * X ^ 7 + 59 * X ^ 8 + 9 * X ^ 9 + 2 * X ^ 10 + 23 * X ^ 11 + 45 * X ^ 12 + 42 * X ^ 13) t30 (by
      dsimp only [f, t15, t30]
      ring_nf <;> reduce_mod_char <;> ring)
  let t60 : (ZMod 61)[X] := 4 + 28 * X + 25 * X ^ 2 + 57 * X ^ 3 + 59 * X ^ 4 + 60 * X ^ 5 + 60 * X ^ 6 + 42 * X ^ 7 + 36 * X ^ 8 + 19 * X ^ 9 + 23 * X ^ 10 + 50 * X ^ 11 + 46 * X ^ 12 + 31 * X ^ 13 + 59 * X ^ 14
  have h60 : (AdjoinRoot.mk f r3) ^ 60 = AdjoinRoot.mk f t60 := by
    rw [show (60 : ℕ) = 30 + 30 by decide, pow_add, h30]
    exact mul_residue f t30 t30 (34 + 33 * X + 24 * X ^ 2 + 43 * X ^ 3 + 17 * X ^ 4 + 13 * X ^ 5 + 28 * X ^ 6 + 60 * X ^ 7 + 12 * X ^ 8 + 56 * X ^ 9 + 16 * X ^ 10 + 49 * X ^ 11 + 39 * X ^ 12 + 56 * X ^ 13) t60 (by
      dsimp only [f, t30, t60]
      ring_nf <;> reduce_mod_char <;> ring)
  have h61 : (AdjoinRoot.mk f r3) ^ 61 = AdjoinRoot.mk f r4 := by
    rw [show (61 : ℕ) = 60 + 1 by decide, pow_add, h60, h1]
    exact mul_residue f t60 r3 (1 + 57 * X + 57 * X ^ 2 + 32 * X ^ 3 + 27 * X ^ 4 + 42 * X ^ 5 + 11 * X ^ 6 + 8 * X ^ 7 + 42 * X ^ 8 + 45 * X ^ 9 + 57 * X ^ 10 + 43 * X ^ 11 + 34 * X ^ 12 + 23 * X ^ 13) r4 (by
      dsimp only [f, t60, r3, r4]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob4 :
    AdjoinRoot.mk f (X ^ (61 ^ 4)) = AdjoinRoot.mk f r4 := by
  change AdjoinRoot.mk f (X ^ (61 ^ (3 + 1))) = _
  rw [show (61 ^ (3 + 1) : ℕ) = 61 ^ 3 * 61 by exact pow_succ _ _,
    pow_mul, map_pow, frob3, step4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime4 : IsCoprime f (X ^ (61 ^ 4) - X) := by
  refine coprime_of_remainder (r := r4 - X) ?_ ?_
  · simp only [map_sub, frob4]
  · refine ⟨47 + 30 * X + 51 * X ^ 2 + 2 * X ^ 3 + 17 * X ^ 4 + 32 * X ^ 5 + 43 * X ^ 6 + 5 * X ^ 7 + 49 * X ^ 8 + 53 * X ^ 9 + 56 * X ^ 10 + 11 * X ^ 11 + 55 * X ^ 12 + 25 * X ^ 13, 5 + 6 * X + 7 * X ^ 2 + 48 * X ^ 3 + 31 * X ^ 4 + 33 * X ^ 5 + 13 * X ^ 6 + 42 * X ^ 7 + 44 * X ^ 8 + 8 * X ^ 9 + 50 * X ^ 10 + 21 * X ^ 11 + 22 * X ^ 12 + 33 * X ^ 13 + 26 * X ^ 14, ?_⟩
    dsimp only [f, r4]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r5 : (ZMod 61)[X] :=
  48 + 23 * X + 14 * X ^ 2 + 21 * X ^ 3 + 19 * X ^ 4 + 45 * X ^ 5 + 15 * X ^ 6 + 28 * X ^ 7 + 40 * X ^ 8 + 42 * X ^ 9 + 32 * X ^ 10 + 58 * X ^ 11 + 13 * X ^ 13 + 42 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step5 :
    (AdjoinRoot.mk f r4) ^ 61 = AdjoinRoot.mk f r5 := by
  have h1 : (AdjoinRoot.mk f r4) ^ 1 = AdjoinRoot.mk f r4 := pow_one _
  let t2 : (ZMod 61)[X] := 1 + 15 * X + 53 * X ^ 2 + 50 * X ^ 3 + 20 * X ^ 4 + 19 * X ^ 5 + 39 * X ^ 6 + 8 * X ^ 7 + 50 * X ^ 8 + 12 * X ^ 9 + 19 * X ^ 10 + 49 * X ^ 11 + 5 * X ^ 12 + 60 * X ^ 13 + 55 * X ^ 14
  have h2 : (AdjoinRoot.mk f r4) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r4 r4 (56 + 33 * X + 24 * X ^ 2 + 19 * X ^ 3 + 52 * X ^ 4 + 50 * X ^ 5 + 39 * X ^ 6 + 42 * X ^ 7 + 52 * X ^ 8 + 34 * X ^ 9 + 16 * X ^ 10 + 38 * X ^ 11 + 53 * X ^ 12 + 3 * X ^ 13) t2 (by
      dsimp only [f, r4, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 61)[X] := 18 + 25 * X + 32 * X ^ 2 + 46 * X ^ 3 + 4 * X ^ 4 + 2 * X ^ 5 + 9 * X ^ 6 + 10 * X ^ 7 + 28 * X ^ 8 + 33 * X ^ 9 + 14 * X ^ 10 + 23 * X ^ 11 + 9 * X ^ 12 + 15 * X ^ 13 + 31 * X ^ 14
  have h3 : (AdjoinRoot.mk f r4) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r4 (12 + X + 3 * X ^ 2 + 25 * X ^ 3 + 29 * X ^ 4 + 35 * X ^ 5 + 8 * X ^ 6 + 11 * X ^ 7 + 20 * X ^ 8 + 49 * X ^ 9 + 16 * X ^ 10 + 13 * X ^ 11 + 2 * X ^ 12 + 48 * X ^ 13) t3 (by
      dsimp only [f, t2, r4, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 61)[X] := 9 + X + 57 * X ^ 2 + 41 * X ^ 3 + 20 * X ^ 4 + 13 * X ^ 5 + 4 * X ^ 6 + 12 * X ^ 7 + 31 * X ^ 8 + 48 * X ^ 9 + 32 * X ^ 10 + 43 * X ^ 11 + 9 * X ^ 13 + 10 * X ^ 14
  have h6 : (AdjoinRoot.mk f r4) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (1 + X + 54 * X ^ 2 + 17 * X ^ 3 + 56 * X ^ 4 + 45 * X ^ 5 + 31 * X ^ 6 + 40 * X ^ 7 + 47 * X ^ 8 + X ^ 9 + 48 * X ^ 10 + 30 * X ^ 11 + 55 * X ^ 12 + 46 * X ^ 13) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 61)[X] := 43 + 22 * X + 27 * X ^ 2 + 7 * X ^ 3 + 55 * X ^ 4 + 57 * X ^ 5 + 3 * X ^ 6 + 33 * X ^ 7 + 30 * X ^ 8 + 34 * X ^ 9 + 13 * X ^ 10 + 45 * X ^ 11 + 42 * X ^ 12 + 39 * X ^ 13 + 12 * X ^ 14
  have h7 : (AdjoinRoot.mk f r4) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r4 (4 + 2 * X + 39 * X ^ 2 + 41 * X ^ 3 + 44 * X ^ 4 + 37 * X ^ 5 + 25 * X ^ 6 + 7 * X ^ 7 + 13 * X ^ 8 + 48 * X ^ 9 + 57 * X ^ 10 + 41 * X ^ 11 + 60 * X ^ 12 + 42 * X ^ 13) t7 (by
      dsimp only [f, t6, r4, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 61)[X] := 29 + 2 * X + 48 * X ^ 2 + 48 * X ^ 3 + 36 * X ^ 4 + 2 * X ^ 5 + 21 * X ^ 6 + 39 * X ^ 7 + 50 * X ^ 8 + 37 * X ^ 9 + 7 * X ^ 10 + 24 * X ^ 11 + 38 * X ^ 12 + 16 * X ^ 14
  have h14 : (AdjoinRoot.mk f r4) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (60 + 40 * X + 49 * X ^ 2 + 17 * X ^ 3 + 47 * X ^ 4 + 46 * X ^ 5 + 50 * X ^ 6 + 4 * X ^ 7 + 51 * X ^ 8 + 29 * X ^ 9 + 11 * X ^ 10 + 58 * X ^ 11 + 3 * X ^ 12 + 22 * X ^ 13) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t15 : (ZMod 61)[X] := 8 + 9 * X + 5 * X ^ 2 + 16 * X ^ 3 + 13 * X ^ 4 + 19 * X ^ 5 + 25 * X ^ 6 + 59 * X ^ 7 + 30 * X ^ 8 + 32 * X ^ 9 + 41 * X ^ 10 + 11 * X ^ 11 + 45 * X ^ 12 + 22 * X ^ 13 + 34 * X ^ 14
  have h15 : (AdjoinRoot.mk f r4) ^ 15 = AdjoinRoot.mk f t15 := by
    rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, h14, h1]
    exact mul_residue f t14 r4 (9 + 27 * X + 49 * X ^ 2 + 13 * X ^ 3 + 14 * X ^ 4 + 6 * X ^ 5 + 24 * X ^ 6 + 24 * X ^ 7 + 39 * X ^ 8 + X ^ 9 + 56 * X ^ 10 + 40 * X ^ 11 + 16 * X ^ 12 + 55 * X ^ 13) t15 (by
      dsimp only [f, t14, r4, t15]
      ring_nf <;> reduce_mod_char <;> ring)
  let t30 : (ZMod 61)[X] := 38 + 60 * X + 11 * X ^ 2 + X ^ 3 + 34 * X ^ 4 + 34 * X ^ 5 + 21 * X ^ 6 + 20 * X ^ 7 + 11 * X ^ 8 + 39 * X ^ 9 + 2 * X ^ 10 + 10 * X ^ 11 + 46 * X ^ 12 + 57 * X ^ 13 + 34 * X ^ 14
  have h30 : (AdjoinRoot.mk f r4) ^ 30 = AdjoinRoot.mk f t30 := by
    rw [show (30 : ℕ) = 15 + 15 by decide, pow_add, h15]
    exact mul_residue f t15 t15 (27 + 42 * X + 40 * X ^ 2 + 30 * X ^ 3 + 24 * X ^ 4 + 5 * X ^ 5 + 3 * X ^ 6 + 18 * X ^ 7 + 19 * X ^ 8 + 36 * X ^ 9 + 2 * X ^ 10 + 18 * X ^ 11 + 40 * X ^ 12 + 58 * X ^ 13) t30 (by
      dsimp only [f, t15, t30]
      ring_nf <;> reduce_mod_char <;> ring)
  let t60 : (ZMod 61)[X] := 22 + 48 * X + 45 * X ^ 2 + 8 * X ^ 3 + 15 * X ^ 4 + 24 * X ^ 5 + 60 * X ^ 6 + 42 * X ^ 7 + 19 * X ^ 8 + 18 * X ^ 9 + 20 * X ^ 10 + 51 * X ^ 11 + 58 * X ^ 12 + 18 * X ^ 13 + 45 * X ^ 14
  have h60 : (AdjoinRoot.mk f r4) ^ 60 = AdjoinRoot.mk f t60 := by
    rw [show (60 : ℕ) = 30 + 30 by decide, pow_add, h30]
    exact mul_residue f t30 t30 (8 + 45 * X + 23 * X ^ 3 + 24 * X ^ 4 + 44 * X ^ 6 + 24 * X ^ 8 + 3 * X ^ 9 + 30 * X ^ 10 + 22 * X ^ 11 + 41 * X ^ 12 + 58 * X ^ 13) t60 (by
      dsimp only [f, t30, t60]
      ring_nf <;> reduce_mod_char <;> ring)
  have h61 : (AdjoinRoot.mk f r4) ^ 61 = AdjoinRoot.mk f r5 := by
    rw [show (61 : ℕ) = 60 + 1 by decide, pow_add, h60, h1]
    exact mul_residue f t60 r4 (6 + 8 * X + 6 * X ^ 2 + 24 * X ^ 3 + 19 * X ^ 4 + 52 * X ^ 5 + 21 * X ^ 6 + 26 * X ^ 7 + 44 * X ^ 8 + 8 * X ^ 9 + 10 * X ^ 10 + 3 * X ^ 11 + 23 * X ^ 12 + 6 * X ^ 13) r5 (by
      dsimp only [f, t60, r4, r5]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob5 :
    AdjoinRoot.mk f (X ^ (61 ^ 5)) = AdjoinRoot.mk f r5 := by
  change AdjoinRoot.mk f (X ^ (61 ^ (4 + 1))) = _
  rw [show (61 ^ (4 + 1) : ℕ) = 61 ^ 4 * 61 by exact pow_succ _ _,
    pow_mul, map_pow, frob4, step5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime5 : IsCoprime f (X ^ (61 ^ 5) - X) := by
  refine coprime_of_remainder (r := r5 - X) ?_ ?_
  · simp only [map_sub, frob5]
  · refine ⟨35 + 41 * X + 18 * X ^ 2 + 38 * X ^ 3 + 12 * X ^ 4 + 60 * X ^ 5 + 18 * X ^ 6 + 16 * X ^ 7 + 9 * X ^ 8 + 34 * X ^ 9 + 12 * X ^ 10 + 56 * X ^ 11 + 26 * X ^ 12 + 42 * X ^ 13, 55 + 3 * X + 57 * X ^ 2 + 5 * X ^ 3 + 38 * X ^ 4 + 59 * X ^ 5 + 55 * X ^ 6 + 48 * X ^ 7 + 7 * X ^ 8 + 21 * X ^ 9 + 46 * X ^ 10 + 15 * X ^ 11 + 43 * X ^ 12 + 13 * X ^ 13 + 60 * X ^ 14, ?_⟩
    dsimp only [f, r5]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r6 : (ZMod 61)[X] :=
  29 + 58 * X + 33 * X ^ 2 + 59 * X ^ 3 + 46 * X ^ 5 + 35 * X ^ 6 + 20 * X ^ 7 + 2 * X ^ 8 + 40 * X ^ 9 + 40 * X ^ 10 + 24 * X ^ 11 + 22 * X ^ 12 + 48 * X ^ 13 + 27 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step6 :
    (AdjoinRoot.mk f r5) ^ 61 = AdjoinRoot.mk f r6 := by
  have h1 : (AdjoinRoot.mk f r5) ^ 1 = AdjoinRoot.mk f r5 := pow_one _
  let t2 : (ZMod 61)[X] := 49 + 50 * X + 3 * X ^ 2 + X ^ 4 + 59 * X ^ 5 + 23 * X ^ 6 + 17 * X ^ 7 + 32 * X ^ 8 + 50 * X ^ 9 + 17 * X ^ 10 + 35 * X ^ 11 + 59 * X ^ 12 + 29 * X ^ 13 + 39 * X ^ 14
  have h2 : (AdjoinRoot.mk f r5) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r5 r5 (12 + 3 * X + 53 * X ^ 2 + 30 * X ^ 3 + 40 * X ^ 4 + 54 * X ^ 5 + 18 * X ^ 6 + 8 * X ^ 7 + 51 * X ^ 8 + 39 * X ^ 9 + 11 * X ^ 10 + 49 * X ^ 11 + 48 * X ^ 12 + 56 * X ^ 13) t2 (by
      dsimp only [f, r5, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 61)[X] := 3 + 19 * X + 42 * X ^ 2 + 28 * X ^ 3 + 13 * X ^ 5 + 58 * X ^ 6 + 27 * X ^ 7 + 49 * X ^ 8 + 57 * X ^ 9 + 4 * X ^ 10 + 43 * X ^ 11 + 43 * X ^ 12 + 21 * X ^ 13 + 40 * X ^ 14
  have h3 : (AdjoinRoot.mk f r5) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r5 (58 + 38 * X + 20 * X ^ 2 + 29 * X ^ 3 + 13 * X ^ 4 + 11 * X ^ 5 + 16 * X ^ 6 + 26 * X ^ 7 + 7 * X ^ 8 + 45 * X ^ 9 + 35 * X ^ 10 + 11 * X ^ 11 + 41 * X ^ 12 + 52 * X ^ 13) t3 (by
      dsimp only [f, t2, r5, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 61)[X] := 16 + 2 * X + 26 * X ^ 2 + 22 * X ^ 3 + 10 * X ^ 4 + 13 * X ^ 5 + 22 * X ^ 6 + 4 * X ^ 7 + 14 * X ^ 8 + 55 * X ^ 9 + 38 * X ^ 10 + 39 * X ^ 11 + 20 * X ^ 12 + 55 * X ^ 13 + 9 * X ^ 14
  have h6 : (AdjoinRoot.mk f r5) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (42 + 35 * X + 56 * X ^ 2 + 34 * X ^ 3 + 45 * X ^ 4 + 25 * X ^ 5 + 56 * X ^ 6 + 8 * X ^ 7 + 46 * X ^ 8 + 44 * X ^ 9 + 10 * X ^ 10 + 38 * X ^ 11 + 16 * X ^ 12 + 14 * X ^ 13) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 61)[X] := 56 + 23 * X + 35 * X ^ 2 + 42 * X ^ 3 + 42 * X ^ 4 + 48 * X ^ 5 + 47 * X ^ 7 + 19 * X ^ 8 + 7 * X ^ 9 + 9 * X ^ 10 + 25 * X ^ 11 + 48 * X ^ 12 + 24 * X ^ 13 + 33 * X ^ 14
  have h7 : (AdjoinRoot.mk f r5) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r5 (59 + 45 * X + 49 * X ^ 2 + 24 * X ^ 3 + 54 * X ^ 4 + 47 * X ^ 5 + 9 * X ^ 6 + 39 * X ^ 7 + 9 * X ^ 8 + 15 * X ^ 9 + 21 * X ^ 10 + 21 * X ^ 11 + 16 * X ^ 12 + 12 * X ^ 13) t7 (by
      dsimp only [f, t6, r5, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 61)[X] := 56 + 12 * X + 16 * X ^ 2 + 30 * X ^ 3 + 19 * X ^ 4 + 35 * X ^ 5 + 27 * X ^ 6 + 52 * X ^ 7 + 15 * X ^ 8 + 58 * X ^ 9 + 17 * X ^ 10 + 3 * X ^ 11 + 41 * X ^ 12 + 17 * X ^ 13 + 12 * X ^ 14
  have h14 : (AdjoinRoot.mk f r5) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (3 + 8 * X + 23 * X ^ 2 + X ^ 3 + 3 * X ^ 4 + 30 * X ^ 5 + X ^ 6 + 11 * X ^ 7 + 37 * X ^ 8 + 58 * X ^ 9 + 47 * X ^ 10 + 56 * X ^ 11 + 22 * X ^ 12 + 52 * X ^ 13) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t15 : (ZMod 61)[X] := 45 + 18 * X + 55 * X ^ 2 + 36 * X ^ 3 + 45 * X ^ 4 + X ^ 5 + 14 * X ^ 6 + 31 * X ^ 7 + 40 * X ^ 8 + 4 * X ^ 9 + X ^ 10 + X ^ 11 + 57 * X ^ 12 + 55 * X ^ 13 + 38 * X ^ 14
  have h15 : (AdjoinRoot.mk f r5) ^ 15 = AdjoinRoot.mk f t15 := by
    rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, h14, h1]
    exact mul_residue f t14 r5 (2 + 19 * X + 16 * X ^ 2 + 24 * X ^ 3 + 30 * X ^ 4 + 23 * X ^ 5 + 36 * X ^ 6 + 27 * X ^ 7 + 38 * X ^ 8 + 5 * X ^ 9 + 7 * X ^ 10 + 46 * X ^ 11 + 14 * X ^ 12 + 16 * X ^ 13) t15 (by
      dsimp only [f, t14, r5, t15]
      ring_nf <;> reduce_mod_char <;> ring)
  let t30 : (ZMod 61)[X] := 25 + 44 * X + 19 * X ^ 2 + 6 * X ^ 3 + 53 * X ^ 4 + 45 * X ^ 5 + 41 * X ^ 6 + 50 * X ^ 7 + 30 * X ^ 8 + 30 * X ^ 9 + 6 * X ^ 10 + 23 * X ^ 11 + 26 * X ^ 12 + 42 * X ^ 13 + 4 * X ^ 14
  have h30 : (AdjoinRoot.mk f r5) ^ 30 = AdjoinRoot.mk f t30 := by
    rw [show (30 : ℕ) = 15 + 15 by decide, pow_add, h15]
    exact mul_residue f t15 t15 (17 + 31 * X + 26 * X ^ 2 + 42 * X ^ 3 + 44 * X ^ 4 + 49 * X ^ 5 + 19 * X ^ 6 + 24 * X ^ 7 + 43 * X ^ 8 + 17 * X ^ 9 + 60 * X ^ 10 + 38 * X ^ 11 + 4 * X ^ 12 + 41 * X ^ 13) t30 (by
      dsimp only [f, t15, t30]
      ring_nf <;> reduce_mod_char <;> ring)
  let t60 : (ZMod 61)[X] := 57 + 58 * X + 4 * X ^ 2 + 34 * X ^ 3 + 43 * X ^ 4 + 57 * X ^ 5 + 12 * X ^ 6 + 16 * X ^ 7 + 22 * X ^ 8 + 41 * X ^ 9 + 34 * X ^ 10 + 51 * X ^ 11 + 10 * X ^ 12 + 10 * X ^ 13 + 60 * X ^ 14
  have h60 : (AdjoinRoot.mk f r5) ^ 60 = AdjoinRoot.mk f t60 := by
    rw [show (60 : ℕ) = 30 + 30 by decide, pow_add, h30]
    exact mul_residue f t30 t30 (8 + 52 * X + 32 * X ^ 2 + 49 * X ^ 3 + 15 * X ^ 4 + 31 * X ^ 5 + 54 * X ^ 6 + 58 * X ^ 7 + 5 * X ^ 8 + 29 * X ^ 9 + 29 * X ^ 10 + 35 * X ^ 11 + 29 * X ^ 12 + 16 * X ^ 13) t60 (by
      dsimp only [f, t30, t60]
      ring_nf <;> reduce_mod_char <;> ring)
  have h61 : (AdjoinRoot.mk f r5) ^ 61 = AdjoinRoot.mk f r6 := by
    rw [show (61 : ℕ) = 60 + 1 by decide, pow_add, h60, h1]
    exact mul_residue f t60 r5 (45 + 51 * X + 16 * X ^ 2 + 45 * X ^ 3 + 36 * X ^ 4 + 52 * X ^ 5 + 14 * X ^ 6 + 21 * X ^ 7 + 45 * X ^ 8 + 52 * X ^ 9 + 53 * X ^ 10 + 14 * X ^ 11 + 31 * X ^ 12 + 19 * X ^ 13) r6 (by
      dsimp only [f, t60, r5, r6]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob6 :
    AdjoinRoot.mk f (X ^ (61 ^ 6)) = AdjoinRoot.mk f r6 := by
  change AdjoinRoot.mk f (X ^ (61 ^ (5 + 1))) = _
  rw [show (61 ^ (5 + 1) : ℕ) = 61 ^ 5 * 61 by exact pow_succ _ _,
    pow_mul, map_pow, frob5, step6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime6 : IsCoprime f (X ^ (61 ^ 6) - X) := by
  refine coprime_of_remainder (r := r6 - X) ?_ ?_
  · simp only [map_sub, frob6]
  · refine ⟨24 + 31 * X + 29 * X ^ 2 + 11 * X ^ 3 + 18 * X ^ 4 + 55 * X ^ 5 + 15 * X ^ 6 + 23 * X ^ 7 + 56 * X ^ 8 + 13 * X ^ 9 + 17 * X ^ 10 + 35 * X ^ 11 + 60 * X ^ 12 + 31 * X ^ 13, 17 + 30 * X + 31 * X ^ 2 + 57 * X ^ 3 + 37 * X ^ 4 + 49 * X ^ 5 + 41 * X ^ 6 + 11 * X ^ 7 + 52 * X ^ 8 + 47 * X ^ 9 + 46 * X ^ 10 + 18 * X ^ 11 + 54 * X ^ 12 + 56 * X ^ 13 + 35 * X ^ 14, ?_⟩
    dsimp only [f, r6]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r7 : (ZMod 61)[X] :=
  44 * X + 35 * X ^ 2 + 36 * X ^ 3 + 23 * X ^ 4 + 48 * X ^ 5 + 12 * X ^ 6 + 5 * X ^ 7 + 31 * X ^ 8 + 25 * X ^ 9 + 12 * X ^ 10 + 3 * X ^ 11 + 4 * X ^ 12 + 23 * X ^ 13 + 37 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step7 :
    (AdjoinRoot.mk f r6) ^ 61 = AdjoinRoot.mk f r7 := by
  have h1 : (AdjoinRoot.mk f r6) ^ 1 = AdjoinRoot.mk f r6 := pow_one _
  let t2 : (ZMod 61)[X] := 59 + 15 * X + 43 * X ^ 2 + 10 * X ^ 3 + 54 * X ^ 4 + 19 * X ^ 5 + 6 * X ^ 6 + 48 * X ^ 7 + 25 * X ^ 8 + 7 * X ^ 9 + 11 * X ^ 10 + 24 * X ^ 11 + 12 * X ^ 12 + 31 * X ^ 13 + 56 * X ^ 14
  have h2 : (AdjoinRoot.mk f r6) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r6 r6 (5 + 49 * X + 54 * X ^ 2 + 13 * X ^ 3 + 12 * X ^ 4 + 50 * X ^ 5 + 24 * X ^ 6 + 2 * X ^ 7 + 21 * X ^ 8 + 30 * X ^ 9 + 18 * X ^ 10 + 12 * X ^ 11 + 38 * X ^ 12 + 58 * X ^ 13) t2 (by
      dsimp only [f, r6, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 61)[X] := 37 + 6 * X + 12 * X ^ 2 + 26 * X ^ 3 + 48 * X ^ 4 + 15 * X ^ 5 + 5 * X ^ 6 + 47 * X ^ 7 + 31 * X ^ 8 + 29 * X ^ 9 + 40 * X ^ 10 + 42 * X ^ 12 + 25 * X ^ 13 + 15 * X ^ 14
  have h3 : (AdjoinRoot.mk f r6) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r6 (21 + 31 * X + 15 * X ^ 2 + 15 * X ^ 3 + 47 * X ^ 4 + 33 * X ^ 5 + 34 * X ^ 6 + 45 * X ^ 7 + 59 * X ^ 8 + 18 * X ^ 9 + 4 * X ^ 10 + 37 * X ^ 11 + 42 * X ^ 12 + 48 * X ^ 13) t3 (by
      dsimp only [f, t2, r6, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 61)[X] := 46 + 32 * X + X ^ 2 + 40 * X ^ 3 + X ^ 5 + 31 * X ^ 6 + 5 * X ^ 7 + 29 * X ^ 8 + 29 * X ^ 9 + 30 * X ^ 10 + 17 * X ^ 11 + 25 * X ^ 12 + 26 * X ^ 13 + 58 * X ^ 14
  have h6 : (AdjoinRoot.mk f r6) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (53 + 57 * X + 28 * X ^ 2 + 34 * X ^ 3 + 60 * X ^ 4 + 29 * X ^ 5 + 46 * X ^ 6 + 22 * X ^ 7 + 44 * X ^ 8 + 60 * X ^ 9 + 15 * X ^ 10 + 27 * X ^ 11 + 28 * X ^ 12 + 42 * X ^ 13) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 61)[X] := 26 + 16 * X ^ 2 + 17 * X ^ 3 + 32 * X ^ 4 + 29 * X ^ 5 + 50 * X ^ 6 + 17 * X ^ 7 + 16 * X ^ 8 + 5 * X ^ 9 + 55 * X ^ 10 + 31 * X ^ 11 + 55 * X ^ 12 + 46 * X ^ 13 + 54 * X ^ 14
  have h7 : (AdjoinRoot.mk f r6) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r6 (21 + 36 * X + 53 * X ^ 2 + 36 * X ^ 3 + 39 * X ^ 4 + X ^ 5 + 40 * X ^ 6 + 27 * X ^ 7 + 51 * X ^ 8 + 54 * X ^ 9 + 28 * X ^ 10 + 8 * X ^ 11 + 42 * X ^ 12 + 41 * X ^ 13) t7 (by
      dsimp only [f, t6, r6, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 61)[X] := 49 + 51 * X + 40 * X ^ 2 + 59 * X ^ 3 + 56 * X ^ 4 + 48 * X ^ 5 + 30 * X ^ 6 + 58 * X ^ 7 + 18 * X ^ 9 + 29 * X ^ 10 + 9 * X ^ 11 + 43 * X ^ 12 + 59 * X ^ 13 + 37 * X ^ 14
  have h14 : (AdjoinRoot.mk f r6) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (20 + 53 * X + X ^ 2 + 60 * X ^ 3 + 20 * X ^ 4 + 18 * X ^ 5 + 32 * X ^ 6 + 14 * X ^ 7 + 38 * X ^ 8 + X ^ 9 + 48 * X ^ 10 + 57 * X ^ 11 + 59 * X ^ 12 + 49 * X ^ 13) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t15 : (ZMod 61)[X] := 58 + 4 * X + 32 * X ^ 2 + 14 * X ^ 3 + 33 * X ^ 4 + 48 * X ^ 5 + 48 * X ^ 6 + 16 * X ^ 7 + 40 * X ^ 8 + 19 * X ^ 9 + 23 * X ^ 10 + 56 * X ^ 11 + 22 * X ^ 12 + 31 * X ^ 13 + 37 * X ^ 14
  have h15 : (AdjoinRoot.mk f r6) ^ 15 = AdjoinRoot.mk f t15 := by
    rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, h14, h1]
    exact mul_residue f t14 r6 (57 + 37 * X + 57 * X ^ 2 + 20 * X ^ 3 + 12 * X ^ 4 + 17 * X ^ 5 + 2 * X ^ 6 + 45 * X ^ 7 + 20 * X ^ 8 + 3 * X ^ 9 + 54 * X ^ 10 + 11 * X ^ 11 + 34 * X ^ 12 + 23 * X ^ 13) t15 (by
      dsimp only [f, t14, r6, t15]
      ring_nf <;> reduce_mod_char <;> ring)
  let t30 : (ZMod 61)[X] := 4 + 23 * X + 46 * X ^ 2 + 48 * X ^ 3 + 60 * X ^ 4 + 9 * X ^ 5 + 30 * X ^ 6 + 59 * X ^ 7 + 44 * X ^ 8 + 53 * X ^ 9 + 44 * X ^ 10 + 34 * X ^ 11 + 39 * X ^ 12 + 54 * X ^ 13 + 26 * X ^ 14
  have h30 : (AdjoinRoot.mk f r6) ^ 30 = AdjoinRoot.mk f t30 := by
    rw [show (30 : ℕ) = 15 + 15 by decide, pow_add, h15]
    exact mul_residue f t15 t15 (31 + 21 * X + 27 * X ^ 2 + 20 * X ^ 3 + 26 * X ^ 4 + 37 * X ^ 5 + 47 * X ^ 6 + 55 * X ^ 7 + 11 * X ^ 8 + 46 * X ^ 9 + 53 * X ^ 10 + 8 * X ^ 11 + 26 * X ^ 12 + 27 * X ^ 13) t30 (by
      dsimp only [f, t15, t30]
      ring_nf <;> reduce_mod_char <;> ring)
  let t60 : (ZMod 61)[X] := 53 + 55 * X + 10 * X ^ 2 + 52 * X ^ 3 + 17 * X ^ 4 + 46 * X ^ 5 + 4 * X ^ 6 + 27 * X ^ 7 + 49 * X ^ 8 + 49 * X ^ 9 + 24 * X ^ 10 + 3 * X ^ 11 + 57 * X ^ 12 + 3 * X ^ 13
  have h60 : (AdjoinRoot.mk f r6) ^ 60 = AdjoinRoot.mk f t60 := by
    rw [show (60 : ℕ) = 30 + 30 by decide, pow_add, h30]
    exact mul_residue f t30 t30 (39 + 35 * X + 33 * X ^ 2 + 60 * X ^ 3 + 30 * X ^ 4 + 34 * X ^ 5 + 19 * X ^ 6 + 37 * X ^ 7 + 8 * X ^ 8 + 58 * X ^ 9 + 54 * X ^ 10 + 32 * X ^ 11 + 9 * X ^ 12 + 5 * X ^ 13) t60 (by
      dsimp only [f, t30, t60]
      ring_nf <;> reduce_mod_char <;> ring)
  have h61 : (AdjoinRoot.mk f r6) ^ 61 = AdjoinRoot.mk f r7 := by
    rw [show (61 : ℕ) = 60 + 1 by decide, pow_add, h60, h1]
    exact mul_residue f t60 r6 (50 + 13 * X + X ^ 2 + 48 * X ^ 3 + 2 * X ^ 4 + 28 * X ^ 5 + 33 * X ^ 6 + 36 * X ^ 7 + 28 * X ^ 8 + 31 * X ^ 9 + 37 * X ^ 10 + 3 * X ^ 11 + 20 * X ^ 12) r7 (by
      dsimp only [f, t60, r6, r7]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob7 :
    AdjoinRoot.mk f (X ^ (61 ^ 7)) = AdjoinRoot.mk f r7 := by
  change AdjoinRoot.mk f (X ^ (61 ^ (6 + 1))) = _
  rw [show (61 ^ (6 + 1) : ℕ) = 61 ^ 6 * 61 by exact pow_succ _ _,
    pow_mul, map_pow, frob6, step7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime7 : IsCoprime f (X ^ (61 ^ 7) - X) := by
  refine coprime_of_remainder (r := r7 - X) ?_ ?_
  · simp only [map_sub, frob7]
  · refine ⟨55 + 45 * X + 55 * X ^ 2 + 40 * X ^ 3 + 29 * X ^ 4 + 40 * X ^ 5 + 24 * X ^ 6 + 20 * X ^ 7 + 58 * X ^ 8 + 46 * X ^ 9 + 14 * X ^ 10 + 53 * X ^ 11 + 25 * X ^ 12 + 44 * X ^ 13, 54 + 21 * X + 16 * X ^ 2 + 5 * X ^ 3 + 28 * X ^ 4 + 33 * X ^ 5 + 27 * X ^ 6 + 6 * X ^ 7 + 6 * X ^ 8 + 16 * X ^ 9 + 42 * X ^ 10 + 26 * X ^ 11 + 50 * X ^ 12 + 42 * X ^ 13 + 12 * X ^ 14, ?_⟩
    dsimp only [f, r7]
    ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cert_degree : f.natDegree = 15 := by
  unfold f
  compute_degree!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cert_monic : f.Monic := by
  unfold f
  monicity!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cert_irred : Irreducible f := by
  apply irreducible_of_frobenius_coprime (n := 15) cert_monic cert_degree (by decide)
  intro d hd hu
  have hu' : d ≤ 7 := hu
  interval_cases d
  · exact frob_coprime1
  · exact frob_coprime2
  · exact frob_coprime3
  · exact frob_coprime4
  · exact frob_coprime5
  · exact frob_coprime6
  · exact frob_coprime7

set_option maxRecDepth 8192 in
private theorem coeff_certificate : ∀ i : Fin 16,
    (sunCoefficient 15 (15 - i.val) : ZMod 61) =
      (#[ 10, 35, 47, 10, 50, 14, 27, 15, 4, 20, 43, 3, 3, 26, 23, 1 ] : Array (ZMod 61))[i.val]! := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem map_reverse : (sunReverse 15).map (Int.castRingHom (ZMod 61)) = f := by
  ext i
  rw [Polynomial.coeff_map, sunReverse_coeff]
  by_cases hi : i ≤ 15
  · rw [if_pos hi]
    change (((sunCoefficient 15 (15 - i) : ℤ) : ZMod 61)) = _
    rw [Int.cast_natCast, coeff_certificate ⟨i, by omega⟩]
    interval_cases i <;> norm_num [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · rw [if_neg hi, map_zero]
    have hz : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [cert_degree]; omega : f.natDegree < i)
    exact hz.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certified : Irreducible (OMA.S_oeis_a002893.g 15) := by
  refine irreducible_from_reverse 15 (Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 61)) (sunReverse 15) (sunReverse_monic 15) ?_)
  rw [map_reverse]
  exact cert_irred

end A002893FiniteCertificates.Degree15

namespace A002893FiniteCertificates.Degree21

local instance : Fact (Nat.Prime 239) := ⟨by decide⟩

private noncomputable def f : (ZMod 239)[X] :=
  157 + 60 * X + 178 * X ^ 2 + 181 * X ^ 3 + 36 * X ^ 4 + 62 * X ^ 5 + 220 * X ^ 6 + 12 * X ^ 7 + 56 * X ^ 8 + 96 * X ^ 9 + 130 * X ^ 10 + 182 * X ^ 11 + 129 * X ^ 12 + 107 * X ^ 13 + 168 * X ^ 14 + 191 * X ^ 15 + 210 * X ^ 16 + 69 * X ^ 17 + 25 * X ^ 18 + 27 * X ^ 19 + 165 * X ^ 20 + X ^ 21

private noncomputable def r1 : (ZMod 239)[X] :=
  3 + 224 * X + 57 * X ^ 2 + 96 * X ^ 3 + 91 * X ^ 4 + 218 * X ^ 5 + 154 * X ^ 6 + 22 * X ^ 7 + 71 * X ^ 8 + 208 * X ^ 9 + 45 * X ^ 10 + 59 * X ^ 11 + 72 * X ^ 12 + 46 * X ^ 13 + 188 * X ^ 14 + 94 * X ^ 15 + 86 * X ^ 16 + 200 * X ^ 17 + 142 * X ^ 18 + 94 * X ^ 19 + 216 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step1 :
    (AdjoinRoot.mk f X) ^ 239 = AdjoinRoot.mk f r1 := by
  have h1 : (AdjoinRoot.mk f X) ^ 1 = AdjoinRoot.mk f X := pow_one _
  let t2 : (ZMod 239)[X] := X ^ 2
  have h2 : (AdjoinRoot.mk f X) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f X X (0) t2 (by
      dsimp only [f, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := X ^ 3
  have h3 : (AdjoinRoot.mk f X) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 X (0) t3 (by
      dsimp only [f, t2, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := X ^ 6
  have h6 : (AdjoinRoot.mk f X) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (0) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := X ^ 7
  have h7 : (AdjoinRoot.mk f X) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 X (0) t7 (by
      dsimp only [f, t6, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := X ^ 14
  have h14 : (AdjoinRoot.mk f X) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (0) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 9 + 65 * X + 82 * X ^ 2 + 177 * X ^ 3 + 67 * X ^ 4 + 112 * X ^ 5 + 44 * X ^ 6 + 204 * X ^ 7 + 177 * X ^ 8 + 231 * X ^ 9 + 93 * X ^ 10 + 228 * X ^ 11 + 223 * X ^ 12 + 42 * X ^ 13 + 190 * X ^ 14 + 187 * X ^ 15 + 96 * X ^ 16 + 107 * X ^ 17 + 9 * X ^ 18 + 49 * X ^ 19 + 51 * X ^ 20
  have h28 : (AdjoinRoot.mk f X) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (38 + 49 * X + 131 * X ^ 2 + 58 * X ^ 3 + 161 * X ^ 4 + 191 * X ^ 5 + 74 * X ^ 6 + X ^ 7) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 119 + 56 * X + 69 * X ^ 2 + 172 * X ^ 3 + 14 * X ^ 4 + 12 * X ^ 5 + 125 * X ^ 6 + 149 * X ^ 7 + 216 * X ^ 8 + 61 * X ^ 9 + 54 * X ^ 10 + 132 * X ^ 11 + 102 * X ^ 12 + 24 * X ^ 13 + 78 * X ^ 14 + 9 * X ^ 15 + 232 * X ^ 16 + 162 * X ^ 17 + 27 * X ^ 18 + 66 * X ^ 19 + 238 * X ^ 20
  have h29 : (AdjoinRoot.mk f X) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 X (51) t29 (by
      dsimp only [f, t28, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 113 + 16 * X + 41 * X ^ 2 + 20 * X ^ 3 + 146 * X ^ 4 + 137 * X ^ 5 + 226 * X ^ 6 + 152 * X ^ 7 + 104 * X ^ 8 + 124 * X ^ 9 + 191 * X ^ 10 + 186 * X ^ 11 + 64 * X ^ 12 + 70 * X ^ 13 + 9 * X ^ 14 + 46 * X ^ 15 + 15 * X ^ 16 + 110 * X ^ 17 + 189 * X ^ 18 + 26 * X ^ 19 + 64 * X ^ 20
  have h58 : (AdjoinRoot.mk f X) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (91 + 15 * X + 90 * X ^ 2 + 152 * X ^ 3 + 7 * X ^ 4 + 212 * X ^ 5 + 110 * X ^ 6 + 3 * X ^ 7 + 227 * X ^ 8 + 134 * X ^ 9 + 161 * X ^ 10 + 212 * X ^ 11 + 227 * X ^ 12 + 238 * X ^ 13 + 120 * X ^ 14 + 20 * X ^ 15 + 177 * X ^ 16 + 222 * X ^ 17 + 181 * X ^ 18 + X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 229 + 97 * X + 96 * X ^ 2 + 168 * X ^ 3 + 106 * X ^ 4 + 2 * X ^ 5 + 158 * X ^ 6 + 175 * X ^ 7 + 153 * X ^ 8 + 174 * X ^ 9 + 169 * X ^ 10 + 15 * X ^ 11 + 56 * X ^ 12 + 147 * X ^ 13 + 73 * X ^ 14 + 213 * X ^ 15 + 229 * X ^ 16 + 140 * X ^ 17 + 183 * X ^ 18 + 134 * X ^ 19 + 221 * X ^ 20
  have h59 : (AdjoinRoot.mk f X) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 X (64) t59 (by
      dsimp only [f, t58, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 74 + 11 * X + 40 * X ^ 2 + 199 * X ^ 3 + 15 * X ^ 4 + 98 * X ^ 5 + 151 * X ^ 6 + 99 * X ^ 7 + 165 * X ^ 8 + 11 * X ^ 9 + 10 * X ^ 10 + 174 * X ^ 11 + 168 * X ^ 12 + 75 * X ^ 13 + 144 * X ^ 14 + 228 * X ^ 15 + 57 * X ^ 16 + 78 * X ^ 17 + 96 * X ^ 18 + 123 * X ^ 19 + X ^ 20
  have h118 : (AdjoinRoot.mk f X) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (23 + 96 * X + 143 * X ^ 2 + 46 * X ^ 3 + 91 * X ^ 4 + 7 * X ^ 5 + 99 * X ^ 6 + 107 * X ^ 7 + 41 * X ^ 8 + 14 * X ^ 9 + 202 * X ^ 10 + 30 * X ^ 12 + 18 * X ^ 13 + 201 * X ^ 14 + 38 * X ^ 15 + 3 * X ^ 16 + 208 * X ^ 17 + 32 * X ^ 18 + 85 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 82 + 14 * X + 72 * X ^ 2 + 98 * X ^ 3 + 163 * X ^ 4 + 192 * X ^ 5 + 117 * X ^ 6 + 139 * X ^ 7 + 43 * X ^ 8 + 69 * X ^ 9 + 120 * X ^ 10 + 67 * X ^ 11 + 45 * X ^ 12 + 61 * X ^ 13 + 146 * X ^ 14 + 192 * X ^ 15 + 18 * X ^ 16 + 227 * X ^ 17 + 53 * X ^ 18 + 69 * X ^ 19 + 197 * X ^ 20
  have h119 : (AdjoinRoot.mk f X) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 X (1) t119 (by
      dsimp only [f, t118, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 28 + 81 * X + 158 * X ^ 2 + 69 * X ^ 3 + 127 * X ^ 4 + 232 * X ^ 5 + 174 * X ^ 6 + 143 * X ^ 7 + 229 * X ^ 8 + 178 * X ^ 9 + 54 * X ^ 10 + 33 * X ^ 11 + 47 * X ^ 12 + 165 * X ^ 13 + 203 * X ^ 14 + 117 * X ^ 15 + 118 * X ^ 16 + 140 * X ^ 17 + 197 * X ^ 18 + 155 * X ^ 19 + 172 * X ^ 20
  have h238 : (AdjoinRoot.mk f X) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (169 + 187 * X + 196 * X ^ 2 + 178 * X ^ 3 + 196 * X ^ 4 + 167 * X ^ 5 + 122 * X ^ 6 + 55 * X ^ 7 + 167 * X ^ 8 + 45 * X ^ 9 + 42 * X ^ 10 + 194 * X ^ 11 + 15 * X ^ 12 + 163 * X ^ 13 + 130 * X ^ 14 + 189 * X ^ 15 + 202 * X ^ 16 + 105 * X ^ 17 + 221 * X ^ 18 + 91 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f X) ^ 239 = AdjoinRoot.mk f r1 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 X (172) r1 (by
      dsimp only [f, t238, r1]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob1 :
    AdjoinRoot.mk f (X ^ (239 ^ 1)) = AdjoinRoot.mk f r1 := by
  simpa only [pow_one, map_pow] using step1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime1 : IsCoprime f (X ^ (239 ^ 1) - X) := by
  refine coprime_of_remainder (r := r1 - X) ?_ ?_
  · simp only [map_sub, frob1]
  · refine ⟨155 + 88 * X + 142 * X ^ 2 + 188 * X ^ 3 + 231 * X ^ 4 + 15 * X ^ 5 + 80 * X ^ 6 + 98 * X ^ 7 + 93 * X ^ 8 + 68 * X ^ 9 + 192 * X ^ 10 + 162 * X ^ 11 + 228 * X ^ 12 + 230 * X ^ 13 + 163 * X ^ 14 + 37 * X ^ 15 + 176 * X ^ 16 + 215 * X ^ 17 + 64 * X ^ 18 + 109 * X ^ 19, 174 + 74 * X + 131 * X ^ 2 + 172 * X ^ 3 + 128 * X ^ 4 + 14 * X ^ 5 + 175 * X ^ 6 + 141 * X ^ 7 + 151 * X ^ 8 + 77 * X ^ 9 + 87 * X ^ 10 + 8 * X ^ 11 + 185 * X ^ 12 + 71 * X ^ 13 + 199 * X ^ 14 + 37 * X ^ 15 + 154 * X ^ 16 + 236 * X ^ 17 + 214 * X ^ 18 + 60 * X ^ 19 + 171 * X ^ 20, ?_⟩
    dsimp only [f, r1]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r2 : (ZMod 239)[X] :=
  217 + 121 * X + 14 * X ^ 2 + 237 * X ^ 3 + 2 * X ^ 4 + 25 * X ^ 5 + 200 * X ^ 6 + 173 * X ^ 7 + 8 * X ^ 8 + 43 * X ^ 9 + 195 * X ^ 10 + 129 * X ^ 11 + 2 * X ^ 12 + 159 * X ^ 13 + 85 * X ^ 14 + 8 * X ^ 15 + 196 * X ^ 16 + 122 * X ^ 17 + 94 * X ^ 18 + 100 * X ^ 19 + 176 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step2 :
    (AdjoinRoot.mk f r1) ^ 239 = AdjoinRoot.mk f r2 := by
  have h1 : (AdjoinRoot.mk f r1) ^ 1 = AdjoinRoot.mk f r1 := pow_one _
  let t2 : (ZMod 239)[X] := 218 + 182 * X + 178 * X ^ 2 + 42 * X ^ 3 + 26 * X ^ 4 + 73 * X ^ 5 + 56 * X ^ 6 + 153 * X ^ 7 + 52 * X ^ 8 + 189 * X ^ 9 + 54 * X ^ 10 + 162 * X ^ 11 + 34 * X ^ 12 + 203 * X ^ 13 + 170 * X ^ 14 + 70 * X ^ 15 + 129 * X ^ 16 + 105 * X ^ 18 + 212 * X ^ 19 + 6 * X ^ 20
  have h2 : (AdjoinRoot.mk f r1) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r1 r1 (192 + 103 * X + 228 * X ^ 2 + 199 * X ^ 3 + 236 * X ^ 4 + 230 * X ^ 5 + 148 * X ^ 6 + 111 * X ^ 7 + 182 * X ^ 8 + 115 * X ^ 9 + 80 * X ^ 10 + 197 * X ^ 11 + 53 * X ^ 12 + 3 * X ^ 13 + 65 * X ^ 14 + 33 * X ^ 15 + 84 * X ^ 16 + 140 * X ^ 17 + 167 * X ^ 18 + 51 * X ^ 19) t2 (by
      dsimp only [f, r1, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 227 + 52 * X + 66 * X ^ 2 + 9 * X ^ 3 + 22 * X ^ 4 + 225 * X ^ 5 + 140 * X ^ 6 + 112 * X ^ 7 + 24 * X ^ 8 + 50 * X ^ 9 + 134 * X ^ 10 + 84 * X ^ 11 + 11 * X ^ 12 + 107 * X ^ 13 + 73 * X ^ 14 + 224 * X ^ 15 + 190 * X ^ 16 + 226 * X ^ 17 + 3 * X ^ 18 + 214 * X ^ 19 + 73 * X ^ 20
  have h3 : (AdjoinRoot.mk f r1) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r1 (56 + 69 * X + 188 * X ^ 2 + 209 * X ^ 3 + 70 * X ^ 4 + 54 * X ^ 5 + 90 * X ^ 6 + 26 * X ^ 7 + 151 * X ^ 8 + 25 * X ^ 9 + 190 * X ^ 10 + 170 * X ^ 11 + 169 * X ^ 12 + 55 * X ^ 13 + 53 * X ^ 14 + 90 * X ^ 15 + 133 * X ^ 16 + 110 * X ^ 17 + 55 * X ^ 18 + 101 * X ^ 19) t3 (by
      dsimp only [f, t2, r1, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 42 + 229 * X + 147 * X ^ 2 + 179 * X ^ 3 + 196 * X ^ 4 + 156 * X ^ 5 + 20 * X ^ 6 + 67 * X ^ 7 + 107 * X ^ 8 + 72 * X ^ 9 + 212 * X ^ 10 + 144 * X ^ 11 + 19 * X ^ 12 + 130 * X ^ 13 + 141 * X ^ 14 + 159 * X ^ 15 + 2 * X ^ 16 + 159 * X ^ 17 + 219 * X ^ 18 + 34 * X ^ 19 + 143 * X ^ 20
  have h6 : (AdjoinRoot.mk f r1) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (127 + 143 * X + 179 * X ^ 2 + 159 * X ^ 3 + 124 * X ^ 4 + 167 * X ^ 5 + 109 * X ^ 6 + 40 * X ^ 7 + 50 * X ^ 8 + 82 * X ^ 9 + 8 * X ^ 10 + 198 * X ^ 11 + 69 * X ^ 12 + 66 * X ^ 13 + 70 * X ^ 14 + 160 * X ^ 15 + 106 * X ^ 16 + 15 * X ^ 17 + 170 * X ^ 18 + 71 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 92 + 44 * X + 31 * X ^ 2 + 152 * X ^ 3 + 90 * X ^ 4 + 102 * X ^ 5 + 173 * X ^ 6 + 171 * X ^ 7 + 27 * X ^ 8 + 121 * X ^ 9 + X ^ 10 + 37 * X ^ 11 + 19 * X ^ 12 + 178 * X ^ 13 + 83 * X ^ 14 + 109 * X ^ 15 + 46 * X ^ 16 + 72 * X ^ 17 + 231 * X ^ 18 + 197 * X ^ 19 + 99 * X ^ 20
  have h7 : (AdjoinRoot.mk f r1) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r1 (122 + 127 * X + 176 * X ^ 2 + 30 * X ^ 3 + 234 * X ^ 4 + 2 * X ^ 5 + 201 * X ^ 6 + 195 * X ^ 7 + 89 * X ^ 8 + 139 * X ^ 9 + 73 * X ^ 10 + 238 * X ^ 11 + 44 * X ^ 12 + 236 * X ^ 13 + 170 * X ^ 14 + 177 * X ^ 15 + 167 * X ^ 16 + 154 * X ^ 17 + 148 * X ^ 18 + 57 * X ^ 19) t7 (by
      dsimp only [f, t6, r1, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 7 + 193 * X + 231 * X ^ 2 + 30 * X ^ 3 + 208 * X ^ 4 + 21 * X ^ 5 + 178 * X ^ 6 + 27 * X ^ 7 + 89 * X ^ 8 + 124 * X ^ 9 + 25 * X ^ 10 + 51 * X ^ 11 + 129 * X ^ 12 + 24 * X ^ 13 + 76 * X ^ 14 + 186 * X ^ 15 + 8 * X ^ 16 + 84 * X ^ 17 + 237 * X ^ 18 + 189 * X ^ 19 + 51 * X ^ 20
  have h14 : (AdjoinRoot.mk f r1) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (63 + 145 * X + 33 * X ^ 2 + 206 * X ^ 3 + 190 * X ^ 4 + 132 * X ^ 5 + 56 * X ^ 6 + 237 * X ^ 7 + 78 * X ^ 8 + 112 * X ^ 9 + 65 * X ^ 10 + 200 * X ^ 11 + 111 * X ^ 12 + 220 * X ^ 13 + 174 * X ^ 14 + 113 * X ^ 15 + 167 * X ^ 16 + 125 * X ^ 17 + 197 * X ^ 18 + 2 * X ^ 19) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 159 + 155 * X + 221 * X ^ 2 + 68 * X ^ 3 + 228 * X ^ 4 + 93 * X ^ 5 + 77 * X ^ 7 + 40 * X ^ 8 + 208 * X ^ 9 + 233 * X ^ 10 + 152 * X ^ 11 + 62 * X ^ 12 + 231 * X ^ 13 + 197 * X ^ 14 + 65 * X ^ 15 + 72 * X ^ 16 + 156 * X ^ 17 + 226 * X ^ 18 + 224 * X ^ 19 + 224 * X ^ 20
  have h28 : (AdjoinRoot.mk f r1) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (13 + 28 * X + 94 * X ^ 2 + 8 * X ^ 3 + 126 * X ^ 4 + 130 * X ^ 5 + 110 * X ^ 6 + 33 * X ^ 7 + 34 * X ^ 8 + 67 * X ^ 9 + 93 * X ^ 10 + 158 * X ^ 11 + 204 * X ^ 12 + 75 * X ^ 13 + 100 * X ^ 14 + 139 * X ^ 15 + 236 * X ^ 16 + 36 * X ^ 17 + 237 * X ^ 18 + 211 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 153 + 35 * X + 119 * X ^ 2 + 57 * X ^ 3 + 121 * X ^ 4 + 38 * X ^ 5 + 64 * X ^ 6 + 96 * X ^ 7 + 32 * X ^ 8 + 53 * X ^ 9 + 60 * X ^ 10 + 78 * X ^ 11 + 227 * X ^ 12 + 12 * X ^ 13 + 184 * X ^ 14 + 211 * X ^ 15 + 12 * X ^ 16 + 182 * X ^ 17 + 233 * X ^ 18 + 6 * X ^ 19 + 54 * X ^ 20
  have h29 : (AdjoinRoot.mk f r1) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r1 (66 + 145 * X + 9 * X ^ 2 + 238 * X ^ 3 + 165 * X ^ 4 + 40 * X ^ 5 + 68 * X ^ 6 + 220 * X ^ 7 + 187 * X ^ 8 + 96 * X ^ 9 + 114 * X ^ 10 + 167 * X ^ 11 + 217 * X ^ 12 + 73 * X ^ 13 + X ^ 14 + 73 * X ^ 15 + 52 * X ^ 16 + 96 * X ^ 17 + 87 * X ^ 18 + 106 * X ^ 19) t29 (by
      dsimp only [f, t28, r1, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 153 + 170 * X + 37 * X ^ 2 + 23 * X ^ 3 + 146 * X ^ 4 + 3 * X ^ 5 + 54 * X ^ 6 + 149 * X ^ 7 + 10 * X ^ 8 + 132 * X ^ 9 + 67 * X ^ 10 + 238 * X ^ 11 + 127 * X ^ 12 + 119 * X ^ 13 + 184 * X ^ 14 + 188 * X ^ 15 + 19 * X ^ 16 + 106 * X ^ 17 + 32 * X ^ 18 + 47 * X ^ 19 + 140 * X ^ 20
  have h58 : (AdjoinRoot.mk f r1) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (37 + 190 * X + 163 * X ^ 2 + 107 * X ^ 3 + 48 * X ^ 4 + 194 * X ^ 5 + 217 * X ^ 6 + 90 * X ^ 7 + 21 * X ^ 8 + 146 * X ^ 9 + 146 * X ^ 10 + 50 * X ^ 11 + 173 * X ^ 12 + 174 * X ^ 13 + 133 * X ^ 14 + 109 * X ^ 15 + 154 * X ^ 16 + 104 * X ^ 17 + 137 * X ^ 18 + 48 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 138 + 169 * X + 126 * X ^ 2 + 69 * X ^ 3 + 157 * X ^ 4 + 103 * X ^ 5 + 179 * X ^ 6 + 83 * X ^ 7 + 124 * X ^ 8 + 88 * X ^ 9 + 165 * X ^ 10 + 4 * X ^ 11 + 201 * X ^ 12 + 234 * X ^ 13 + 196 * X ^ 14 + 233 * X ^ 15 + 146 * X ^ 16 + 91 * X ^ 17 + 11 * X ^ 18 + 154 * X ^ 19 + 100 * X ^ 20
  have h59 : (AdjoinRoot.mk f r1) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r1 (238 + 163 * X + 77 * X ^ 2 + 30 * X ^ 3 + 76 * X ^ 4 + 166 * X ^ 5 + 214 * X ^ 6 + 11 * X ^ 7 + 41 * X ^ 8 + 13 * X ^ 9 + 156 * X ^ 10 + 216 * X ^ 11 + 128 * X ^ 12 + 20 * X ^ 13 + 128 * X ^ 14 + 74 * X ^ 15 + 187 * X ^ 16 + 53 * X ^ 17 + 132 * X ^ 18 + 126 * X ^ 19) t59 (by
      dsimp only [f, t58, r1, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 75 + 205 * X + 213 * X ^ 2 + 58 * X ^ 3 + 129 * X ^ 4 + 89 * X ^ 5 + 54 * X ^ 6 + 128 * X ^ 7 + 121 * X ^ 8 + 215 * X ^ 9 + 72 * X ^ 10 + 214 * X ^ 11 + 178 * X ^ 12 + 192 * X ^ 13 + 213 * X ^ 14 + 197 * X ^ 15 + 41 * X ^ 16 + 28 * X ^ 17 + 218 * X ^ 18 + 166 * X ^ 19 + 98 * X ^ 20
  have h118 : (AdjoinRoot.mk f r1) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (133 + 111 * X + 14 * X ^ 2 + 199 * X ^ 3 + 209 * X ^ 4 + 117 * X ^ 5 + 115 * X ^ 6 + 140 * X ^ 7 + 5 * X ^ 8 + 16 * X ^ 9 + 181 * X ^ 10 + 141 * X ^ 11 + 98 * X ^ 12 + 11 * X ^ 13 + 34 * X ^ 14 + 27 * X ^ 15 + 37 * X ^ 16 + 112 * X ^ 17 + 25 * X ^ 18 + 201 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 176 + 235 * X + 196 * X ^ 2 + 26 * X ^ 3 + 133 * X ^ 4 + 171 * X ^ 5 + 51 * X ^ 6 + 89 * X ^ 7 + 98 * X ^ 8 + 5 * X ^ 9 + 139 * X ^ 10 + 189 * X ^ 11 + 129 * X ^ 12 + 9 * X ^ 13 + 138 * X ^ 14 + 37 * X ^ 15 + 140 * X ^ 16 + 2 * X ^ 17 + 194 * X ^ 18 + 158 * X ^ 19 + 55 * X ^ 20
  have h119 : (AdjoinRoot.mk f r1) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r1 (218 + 189 * X + 198 * X ^ 2 + 167 * X ^ 3 + 161 * X ^ 4 + 28 * X ^ 5 + 25 * X ^ 6 + 196 * X ^ 7 + 100 * X ^ 8 + 86 * X ^ 9 + 160 * X ^ 10 + 79 * X ^ 11 + 17 * X ^ 12 + 143 * X ^ 13 + 49 * X ^ 14 + 35 * X ^ 15 + 147 * X ^ 16 + 79 * X ^ 17 + 162 * X ^ 18 + 136 * X ^ 19) t119 (by
      dsimp only [f, t118, r1, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 49 + 119 * X + 100 * X ^ 2 + 160 * X ^ 3 + 81 * X ^ 4 + 119 * X ^ 5 + 183 * X ^ 6 + 213 * X ^ 7 + 136 * X ^ 8 + 174 * X ^ 9 + 3 * X ^ 10 + 156 * X ^ 11 + 210 * X ^ 12 + 179 * X ^ 13 + 94 * X ^ 14 + 235 * X ^ 15 + 48 * X ^ 16 + 150 * X ^ 17 + 234 * X ^ 18 + 43 * X ^ 19 + 123 * X ^ 20
  have h238 : (AdjoinRoot.mk f r1) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (232 + 133 * X + 122 * X ^ 2 + 135 * X ^ 3 + 172 * X ^ 4 + 81 * X ^ 5 + 121 * X ^ 6 + 82 * X ^ 7 + 136 * X ^ 8 + 171 * X ^ 9 + 114 * X ^ 10 + 131 * X ^ 11 + 142 * X ^ 12 + 204 * X ^ 13 + 238 * X ^ 14 + 58 * X ^ 15 + 106 * X ^ 16 + 111 * X ^ 17 + 79 * X ^ 18 + 157 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r1) ^ 239 = AdjoinRoot.mk f r2 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r1 (30 + 200 * X + 219 * X ^ 2 + 87 * X ^ 3 + 238 * X ^ 4 + 171 * X ^ 5 + 183 * X ^ 6 + 71 * X ^ 7 + 91 * X ^ 8 + 226 * X ^ 9 + 2 * X ^ 10 + 171 * X ^ 11 + 144 * X ^ 12 + 158 * X ^ 13 + 181 * X ^ 14 + 93 * X ^ 15 + 212 * X ^ 16 + 69 * X ^ 17 + 75 * X ^ 18 + 39 * X ^ 19) r2 (by
      dsimp only [f, t238, r1, r2]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob2 :
    AdjoinRoot.mk f (X ^ (239 ^ 2)) = AdjoinRoot.mk f r2 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (1 + 1))) = _
  rw [show (239 ^ (1 + 1) : ℕ) = 239 ^ 1 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob1, step2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime2 : IsCoprime f (X ^ (239 ^ 2) - X) := by
  refine coprime_of_remainder (r := r2 - X) ?_ ?_
  · simp only [map_sub, frob2]
  · refine ⟨223 + 78 * X + 189 * X ^ 2 + 100 * X ^ 3 + 238 * X ^ 4 + 85 * X ^ 5 + 232 * X ^ 6 + 21 * X ^ 7 + 97 * X ^ 8 + 81 * X ^ 9 + 197 * X ^ 10 + 133 * X ^ 11 + 195 * X ^ 12 + 131 * X ^ 13 + 75 * X ^ 14 + 99 * X ^ 15 + 99 * X ^ 16 + 49 * X ^ 17 + 52 * X ^ 18 + 19 * X ^ 19, 27 + 204 * X + 9 * X ^ 2 + 232 * X ^ 3 + 113 * X ^ 4 + 28 * X ^ 5 + 233 * X ^ 6 + 114 * X ^ 7 + 44 * X ^ 8 + 44 * X ^ 9 + 98 * X ^ 10 + 175 * X ^ 11 + 238 * X ^ 12 + 37 * X ^ 13 + 189 * X ^ 14 + 25 * X ^ 15 + 150 * X ^ 16 + 230 * X ^ 17 + 99 * X ^ 18 + 155 * X ^ 19 + 61 * X ^ 20, ?_⟩
    dsimp only [f, r2]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r3 : (ZMod 239)[X] :=
  99 + 10 * X + 42 * X ^ 2 + 173 * X ^ 3 + 189 * X ^ 4 + 56 * X ^ 5 + 55 * X ^ 6 + 121 * X ^ 7 + 119 * X ^ 8 + 96 * X ^ 9 + 227 * X ^ 10 + 101 * X ^ 11 + 184 * X ^ 12 + 199 * X ^ 13 + 225 * X ^ 14 + 49 * X ^ 15 + 68 * X ^ 16 + 96 * X ^ 17 + 52 * X ^ 18 + 184 * X ^ 19 + 114 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step3 :
    (AdjoinRoot.mk f r2) ^ 239 = AdjoinRoot.mk f r3 := by
  have h1 : (AdjoinRoot.mk f r2) ^ 1 = AdjoinRoot.mk f r2 := pow_one _
  let t2 : (ZMod 239)[X] := 164 + 12 * X + 42 * X ^ 2 + 198 * X ^ 3 + 5 * X ^ 4 + 114 * X ^ 5 + 216 * X ^ 6 + 127 * X ^ 7 + 48 * X ^ 8 + 115 * X ^ 9 + 128 * X ^ 10 + 218 * X ^ 11 + 101 * X ^ 12 + 226 * X ^ 13 + 232 * X ^ 14 + 183 * X ^ 15 + 48 * X ^ 16 + 165 * X ^ 17 + 76 * X ^ 18 + 42 * X ^ 19 + 183 * X ^ 20
  have h2 : (AdjoinRoot.mk f r2) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r2 r2 (136 + 48 * X + 17 * X ^ 2 + 167 * X ^ 3 + 70 * X ^ 4 + 98 * X ^ 5 + 229 * X ^ 6 + 175 * X ^ 7 + 99 * X ^ 8 + 131 * X ^ 9 + 70 * X ^ 10 + 151 * X ^ 11 + 135 * X ^ 12 + 10 * X ^ 13 + 6 * X ^ 14 + 188 * X ^ 15 + 148 * X ^ 16 + 217 * X ^ 17 + 42 * X ^ 18 + 145 * X ^ 19) t2 (by
      dsimp only [f, r2, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 1 + 160 * X + 232 * X ^ 2 + 226 * X ^ 3 + 86 * X ^ 4 + 28 * X ^ 5 + 162 * X ^ 6 + 177 * X ^ 7 + 129 * X ^ 8 + 150 * X ^ 9 + 197 * X ^ 10 + 14 * X ^ 11 + 135 * X ^ 12 + 11 * X ^ 13 + 32 * X ^ 14 + 70 * X ^ 15 + 191 * X ^ 16 + 237 * X ^ 17 + 21 * X ^ 18 + 25 * X ^ 19 + 65 * X ^ 20
  have h3 : (AdjoinRoot.mk f r2) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r2 (181 + 53 * X + 27 * X ^ 2 + 195 * X ^ 3 + 100 * X ^ 4 + 167 * X ^ 5 + 55 * X ^ 6 + 14 * X ^ 7 + 42 * X ^ 8 + 51 * X ^ 9 + 228 * X ^ 10 + 222 * X ^ 11 + 40 * X ^ 12 + 216 * X ^ 13 + 160 * X ^ 14 + 16 * X ^ 15 + 6 * X ^ 16 + 193 * X ^ 17 + 203 * X ^ 18 + 182 * X ^ 19) t3 (by
      dsimp only [f, t2, r2, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 40 + 4 * X + 220 * X ^ 2 + 125 * X ^ 3 + 171 * X ^ 4 + 190 * X ^ 5 + 146 * X ^ 6 + 199 * X ^ 7 + 136 * X ^ 8 + 21 * X ^ 9 + 53 * X ^ 10 + 17 * X ^ 11 + 75 * X ^ 12 + 156 * X ^ 13 + 236 * X ^ 14 + 181 * X ^ 15 + 119 * X ^ 16 + 232 * X ^ 17 + 46 * X ^ 18 + 61 * X ^ 19 + 132 * X ^ 20
  have h6 : (AdjoinRoot.mk f r2) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (85 + 70 * X + 8 * X ^ 2 + 19 * X ^ 3 + 110 * X ^ 4 + 178 * X ^ 5 + 72 * X ^ 6 + 140 * X ^ 7 + 64 * X ^ 8 + 232 * X ^ 9 + 178 * X ^ 10 + 193 * X ^ 11 + 172 * X ^ 12 + 189 * X ^ 13 + 27 * X ^ 14 + 181 * X ^ 15 + 120 * X ^ 16 + 186 * X ^ 17 + 181 * X ^ 18 + 162 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 189 + 210 * X + 139 * X ^ 2 + 139 * X ^ 3 + 145 * X ^ 4 + 219 * X ^ 5 + 27 * X ^ 6 + 33 * X ^ 7 + 212 * X ^ 8 + 123 * X ^ 9 + 191 * X ^ 10 + 223 * X ^ 11 + 97 * X ^ 12 + 159 * X ^ 13 + 144 * X ^ 14 + 89 * X ^ 15 + 140 * X ^ 16 + 190 * X ^ 17 + 84 * X ^ 18 + 65 * X ^ 19 + 32 * X ^ 20
  have h7 : (AdjoinRoot.mk f r2) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r2 (185 + 45 * X + 124 * X ^ 2 + 57 * X ^ 3 + 220 * X ^ 4 + 153 * X ^ 5 + 177 * X ^ 6 + 233 * X ^ 7 + 5 * X ^ 8 + 172 * X ^ 10 + 98 * X ^ 11 + 10 * X ^ 12 + 229 * X ^ 13 + 167 * X ^ 14 + 151 * X ^ 15 + 111 * X ^ 16 + 148 * X ^ 17 + 77 * X ^ 18 + 49 * X ^ 19) t7 (by
      dsimp only [f, t6, r2, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 56 + 89 * X + 175 * X ^ 2 + 30 * X ^ 3 + 200 * X ^ 4 + 176 * X ^ 5 + 184 * X ^ 6 + 199 * X ^ 7 + 174 * X ^ 8 + 161 * X ^ 9 + 208 * X ^ 10 + 161 * X ^ 11 + 72 * X ^ 12 + 230 * X ^ 13 + 232 * X ^ 14 + 220 * X ^ 15 + 215 * X ^ 16 + 20 * X ^ 17 + 131 * X ^ 18 + 130 * X ^ 19 + 13 * X ^ 20
  have h14 : (AdjoinRoot.mk f r2) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (11 + 92 * X ^ 2 + 182 * X ^ 3 + 27 * X ^ 4 + 177 * X ^ 5 + 178 * X ^ 6 + 60 * X ^ 7 + 22 * X ^ 8 + 100 * X ^ 9 + 42 * X ^ 10 + 167 * X ^ 11 + 201 * X ^ 12 + 184 * X ^ 13 + 68 * X ^ 14 + 19 * X ^ 15 + 141 * X ^ 16 + 131 * X ^ 17 + 110 * X ^ 18 + 68 * X ^ 19) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 106 + 109 * X + 171 * X ^ 2 + 23 * X ^ 3 + 172 * X ^ 4 + 206 * X ^ 5 + 19 * X ^ 6 + 111 * X ^ 7 + 180 * X ^ 8 + 20 * X ^ 9 + 118 * X ^ 10 + 53 * X ^ 11 + 62 * X ^ 12 + 32 * X ^ 13 + 90 * X ^ 14 + 62 * X ^ 15 + 74 * X ^ 16 + 50 * X ^ 17 + 121 * X ^ 18 + 89 * X ^ 19 + 86 * X ^ 20
  have h28 : (AdjoinRoot.mk f r2) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (33 + 140 * X + 132 * X ^ 2 + 181 * X ^ 3 + 129 * X ^ 4 + 65 * X ^ 5 + 222 * X ^ 6 + 146 * X ^ 7 + 55 * X ^ 8 + 146 * X ^ 9 + 193 * X ^ 10 + 116 * X ^ 11 + 67 * X ^ 12 + 82 * X ^ 13 + 219 * X ^ 14 + 108 * X ^ 15 + 219 * X ^ 16 + 131 * X ^ 17 + 112 * X ^ 18 + 169 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 199 + 150 * X + 212 * X ^ 2 + 21 * X ^ 3 + 136 * X ^ 4 + 20 * X ^ 5 + 17 * X ^ 6 + 155 * X ^ 7 + 84 * X ^ 8 + 45 * X ^ 9 + 91 * X ^ 10 + 48 * X ^ 11 + 100 * X ^ 12 + 55 * X ^ 13 + 13 * X ^ 14 + 205 * X ^ 15 + 74 * X ^ 16 + 169 * X ^ 17 + 216 * X ^ 18 + 39 * X ^ 19 + 232 * X ^ 20
  have h29 : (AdjoinRoot.mk f r2) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r2 (197 + 217 * X + 10 * X ^ 2 + 217 * X ^ 3 + 72 * X ^ 4 + 79 * X ^ 5 + 175 * X ^ 6 + 186 * X ^ 7 + 123 * X ^ 8 + 154 * X ^ 9 + 158 * X ^ 10 + 71 * X ^ 11 + 30 * X ^ 12 + 62 * X ^ 13 + 201 * X ^ 14 + 75 * X ^ 15 + 203 * X ^ 16 + X ^ 17 + 235 * X ^ 18 + 79 * X ^ 19) t29 (by
      dsimp only [f, t28, r2, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 152 + 121 * X + 213 * X ^ 2 + 6 * X ^ 3 + 127 * X ^ 4 + 20 * X ^ 5 + 14 * X ^ 6 + 14 * X ^ 7 + 166 * X ^ 8 + 137 * X ^ 9 + 96 * X ^ 10 + 61 * X ^ 11 + 90 * X ^ 12 + 13 * X ^ 13 + 83 * X ^ 14 + 41 * X ^ 15 + 119 * X ^ 16 + 104 * X ^ 17 + 10 * X ^ 18 + 104 * X ^ 19 + 120 * X ^ 20
  have h58 : (AdjoinRoot.mk f r2) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (233 + 158 * X + 93 * X ^ 2 + 214 * X ^ 3 + 176 * X ^ 4 + 210 * X ^ 5 + 157 * X ^ 6 + 221 * X ^ 7 + 218 * X ^ 8 + 196 * X ^ 9 + 58 * X ^ 10 + 128 * X ^ 11 + 71 * X ^ 12 + 238 * X ^ 13 + 107 * X ^ 14 + 225 * X ^ 15 + 214 * X ^ 16 + 195 * X ^ 17 + 212 * X ^ 18 + 49 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 191 + 11 * X + 233 * X ^ 2 + 3 * X ^ 3 + 154 * X ^ 4 + 181 * X ^ 5 + 149 * X ^ 6 + 209 * X ^ 7 + 108 * X ^ 8 + 229 * X ^ 9 + 114 * X ^ 10 + 69 * X ^ 11 + 173 * X ^ 12 + 98 * X ^ 13 + 80 * X ^ 14 + 234 * X ^ 15 + 205 * X ^ 16 + 80 * X ^ 17 + 66 * X ^ 18 + 18 * X ^ 19 + X ^ 20
  have h59 : (AdjoinRoot.mk f r2) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r2 (81 + 92 * X + 52 * X ^ 2 + 119 * X ^ 3 + 38 * X ^ 4 + 161 * X ^ 5 + 20 * X ^ 6 + 126 * X ^ 7 + 58 * X ^ 8 + 69 * X ^ 9 + 185 * X ^ 10 + 238 * X ^ 11 + 4 * X ^ 12 + 214 * X ^ 13 + 217 * X ^ 14 + 11 * X ^ 15 + 149 * X ^ 16 + 55 * X ^ 17 + 10 * X ^ 18 + 88 * X ^ 19) t59 (by
      dsimp only [f, t58, r2, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 80 + 138 * X + 40 * X ^ 2 + 98 * X ^ 3 + 123 * X ^ 4 + 43 * X ^ 5 + 123 * X ^ 6 + 220 * X ^ 7 + 13 * X ^ 8 + 19 * X ^ 9 + 83 * X ^ 10 + 37 * X ^ 11 + 171 * X ^ 12 + 231 * X ^ 13 + 169 * X ^ 14 + 194 * X ^ 15 + 125 * X ^ 16 + 47 * X ^ 17 + 69 * X ^ 18 + 6 * X ^ 19 + 165 * X ^ 20
  have h118 : (AdjoinRoot.mk f r2) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (37 + 234 * X + 159 * X ^ 2 + 39 * X ^ 3 + 233 * X ^ 4 + 238 * X ^ 5 + 163 * X ^ 6 + 176 * X ^ 7 + 142 * X ^ 8 + 238 * X ^ 9 + 38 * X ^ 10 + 223 * X ^ 11 + 171 * X ^ 12 + 195 * X ^ 13 + 130 * X ^ 14 + 26 * X ^ 15 + 58 * X ^ 16 + 204 * X ^ 17 + 110 * X ^ 18 + X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 79 + 17 * X + 135 * X ^ 2 + 84 * X ^ 3 + 95 * X ^ 4 + 141 * X ^ 5 + 68 * X ^ 6 + 29 * X ^ 7 + 137 * X ^ 8 + 128 * X ^ 9 + 145 * X ^ 10 + 132 * X ^ 11 + 142 * X ^ 12 + 86 * X ^ 13 + 91 * X ^ 14 + 229 * X ^ 15 + 185 * X ^ 16 + 161 * X ^ 17 + 224 * X ^ 18 + 118 * X ^ 19 + 3 * X ^ 20
  have h119 : (AdjoinRoot.mk f r2) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r2 (37 + 194 * X + 166 * X ^ 2 + 125 * X ^ 3 + 43 * X ^ 4 + 11 * X ^ 5 + 25 * X ^ 6 + 25 * X ^ 7 + 92 * X ^ 8 + 84 * X ^ 9 + 154 * X ^ 10 + 108 * X ^ 11 + 218 * X ^ 12 + 89 * X ^ 13 + 223 * X ^ 14 + 127 * X ^ 15 + 188 * X ^ 16 + 159 * X ^ 17 + 220 * X ^ 18 + 121 * X ^ 19) t119 (by
      dsimp only [f, t118, r2, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 126 + 29 * X + 177 * X ^ 2 + 54 * X ^ 3 + 99 * X ^ 4 + 213 * X ^ 5 + 53 * X ^ 6 + 90 * X ^ 7 + 137 * X ^ 8 + 110 * X ^ 9 + 67 * X ^ 10 + 168 * X ^ 11 + 235 * X ^ 12 + 69 * X ^ 13 + 3 * X ^ 14 + 78 * X ^ 15 + 97 * X ^ 16 + 77 * X ^ 17 + 167 * X ^ 18 + 4 * X ^ 19 + 101 * X ^ 20
  have h238 : (AdjoinRoot.mk f r2) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (179 + 84 * X + 2 * X ^ 2 + 114 * X ^ 3 + 146 * X ^ 4 + 112 * X ^ 5 + 179 * X ^ 6 + 176 * X ^ 7 + 41 * X ^ 8 + 102 * X ^ 9 + 166 * X ^ 10 + 225 * X ^ 11 + 68 * X ^ 12 + 191 * X ^ 13 + 205 * X ^ 14 + 81 * X ^ 15 + 103 * X ^ 16 + 69 * X ^ 17 + 179 * X ^ 18 + 9 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r2) ^ 239 = AdjoinRoot.mk f r3 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r2 (172 + 181 * X + 131 * X ^ 2 + 74 * X ^ 3 + 223 * X ^ 4 + 14 * X ^ 5 + 98 * X ^ 6 + 187 * X ^ 7 + 5 * X ^ 8 + 15 * X ^ 9 + 102 * X ^ 10 + 11 * X ^ 11 + 27 * X ^ 12 + 183 * X ^ 13 + 236 * X ^ 14 + 72 * X ^ 15 + 86 * X ^ 16 + 113 * X ^ 17 + 17 * X ^ 18 + 90 * X ^ 19) r3 (by
      dsimp only [f, t238, r2, r3]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob3 :
    AdjoinRoot.mk f (X ^ (239 ^ 3)) = AdjoinRoot.mk f r3 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (2 + 1))) = _
  rw [show (239 ^ (2 + 1) : ℕ) = 239 ^ 2 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob2, step3]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime3 : IsCoprime f (X ^ (239 ^ 3) - X) := by
  refine coprime_of_remainder (r := r3 - X) ?_ ?_
  · simp only [map_sub, frob3]
  · refine ⟨23 + 228 * X + 204 * X ^ 2 + 117 * X ^ 3 + 123 * X ^ 4 + 185 * X ^ 5 + 70 * X ^ 6 + 116 * X ^ 7 + 233 * X ^ 8 + 81 * X ^ 9 + 156 * X ^ 10 + 176 * X ^ 11 + 169 * X ^ 12 + 105 * X ^ 13 + 28 * X ^ 14 + 6 * X ^ 15 + 132 * X ^ 16 + 54 * X ^ 17 + 164 * X ^ 18 + 161 * X ^ 19, 77 + 81 * X + 17 * X ^ 2 + 133 * X ^ 3 + 3 * X ^ 4 + 96 * X ^ 5 + 236 * X ^ 6 + 99 * X ^ 7 + 28 * X ^ 8 + 10 * X ^ 9 + 186 * X ^ 10 + 190 * X ^ 11 + 45 * X ^ 12 + 176 * X ^ 13 + 29 * X ^ 14 + 60 * X ^ 15 + 27 * X ^ 16 + 130 * X ^ 17 + 162 * X ^ 18 + 113 * X ^ 19 + 51 * X ^ 20, ?_⟩
    dsimp only [f, r3]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r4 : (ZMod 239)[X] :=
  158 + 216 * X + 177 * X ^ 2 + 165 * X ^ 3 + 78 * X ^ 4 + 73 * X ^ 5 + 228 * X ^ 6 + 106 * X ^ 7 + 195 * X ^ 8 + 104 * X ^ 9 + 144 * X ^ 10 + 112 * X ^ 11 + 90 * X ^ 12 + 49 * X ^ 13 + 60 * X ^ 14 + 186 * X ^ 15 + 212 * X ^ 16 + 78 * X ^ 17 + 12 * X ^ 18 + 142 * X ^ 19 + 170 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step4 :
    (AdjoinRoot.mk f r3) ^ 239 = AdjoinRoot.mk f r4 := by
  have h1 : (AdjoinRoot.mk f r3) ^ 1 = AdjoinRoot.mk f r3 := pow_one _
  let t2 : (ZMod 239)[X] := 33 + 170 * X + 91 * X ^ 2 + 174 * X ^ 3 + 164 * X ^ 4 + 12 * X ^ 5 + 57 * X ^ 6 + 41 * X ^ 7 + 91 * X ^ 8 + 12 * X ^ 9 + 189 * X ^ 10 + 70 * X ^ 11 + 180 * X ^ 12 + 47 * X ^ 13 + 236 * X ^ 14 + 127 * X ^ 15 + 97 * X ^ 16 + 203 * X ^ 17 + 161 * X ^ 18 + 190 * X ^ 19 + 106 * X ^ 20
  have h2 : (AdjoinRoot.mk f r3) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r3 r3 (184 + 200 * X + 179 * X ^ 2 + 184 * X ^ 3 + 96 * X ^ 4 + 95 * X ^ 5 + 196 * X ^ 6 + 155 * X ^ 7 + 180 * X ^ 8 + 196 * X ^ 9 + 141 * X ^ 10 + 54 * X ^ 11 + 10 * X ^ 12 + 100 * X ^ 13 + 163 * X ^ 14 + 175 * X ^ 15 + 66 * X ^ 16 + 122 * X ^ 17 + 95 * X ^ 18 + 90 * X ^ 19) t2 (by
      dsimp only [f, r3, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 99 + 60 * X + 196 * X ^ 2 + 59 * X ^ 3 + 193 * X ^ 4 + 172 * X ^ 5 + 85 * X ^ 6 + 117 * X ^ 7 + 19 * X ^ 8 + 51 * X ^ 9 + 204 * X ^ 10 + X ^ 11 + 122 * X ^ 12 + 187 * X ^ 13 + 217 * X ^ 14 + 45 * X ^ 15 + 98 * X ^ 16 + 83 * X ^ 17 + 93 * X ^ 18 + 88 * X ^ 19 + 7 * X ^ 20
  have h3 : (AdjoinRoot.mk f r3) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r3 (8 + 13 * X + 147 * X ^ 2 + 196 * X ^ 3 + 190 * X ^ 4 + 202 * X ^ 5 + 63 * X ^ 6 + 177 * X ^ 7 + 209 * X ^ 8 + 84 * X ^ 9 + 120 * X ^ 10 + 226 * X ^ 11 + 49 * X ^ 12 + 195 * X ^ 13 + 113 * X ^ 14 + 65 * X ^ 15 + 149 * X ^ 16 + 134 * X ^ 17 + 173 * X ^ 18 + 134 * X ^ 19) t3 (by
      dsimp only [f, t2, r3, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 31 + 73 * X + 78 * X ^ 2 + 19 * X ^ 3 + 109 * X ^ 4 + 237 * X ^ 5 + 195 * X ^ 6 + 173 * X ^ 7 + 180 * X ^ 8 + 114 * X ^ 9 + 210 * X ^ 10 + 145 * X ^ 11 + 168 * X ^ 12 + 122 * X ^ 13 + 211 * X ^ 14 + 135 * X ^ 15 + 170 * X ^ 16 + 194 * X ^ 17 + 43 * X ^ 18 + 227 * X ^ 19 + 187 * X ^ 20
  have h6 : (AdjoinRoot.mk f r3) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (149 + 137 * X + 94 * X ^ 2 + 27 * X ^ 3 + 190 * X ^ 4 + 216 * X ^ 5 + 166 * X ^ 6 + 225 * X ^ 7 + 142 * X ^ 8 + 237 * X ^ 9 + 135 * X ^ 10 + 138 * X ^ 11 + 71 * X ^ 12 + 107 * X ^ 13 + 7 * X ^ 14 + 190 * X ^ 15 + 186 * X ^ 16 + 111 * X ^ 17 + 78 * X ^ 18 + 49 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 142 + 196 * X + 93 * X ^ 2 + 232 * X ^ 3 + 130 * X ^ 4 + 212 * X ^ 5 + 156 * X ^ 6 + 100 * X ^ 7 + 19 * X ^ 8 + 137 * X ^ 9 + 207 * X ^ 10 + 121 * X ^ 11 + 142 * X ^ 12 + 63 * X ^ 13 + 122 * X ^ 14 + 8 * X ^ 15 + 76 * X ^ 16 + 93 * X ^ 17 + 195 * X ^ 18 + 145 * X ^ 19 + 138 * X ^ 20
  have h7 : (AdjoinRoot.mk f r3) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r3 (43 + 213 * X + 76 * X ^ 2 + 87 * X ^ 3 + 215 * X ^ 4 + 61 * X ^ 5 + 8 * X ^ 6 + 92 * X ^ 7 + 7 * X ^ 8 + 105 * X ^ 9 + 121 * X ^ 10 + 50 * X ^ 11 + 206 * X ^ 12 + 128 * X ^ 13 + 137 * X ^ 14 + 47 * X ^ 15 + 14 * X ^ 16 + 114 * X ^ 17 + 190 * X ^ 18 + 47 * X ^ 19) t7 (by
      dsimp only [f, t6, r3, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 42 + 203 * X + 182 * X ^ 2 + 117 * X ^ 3 + 195 * X ^ 4 + 155 * X ^ 5 + 75 * X ^ 6 + 222 * X ^ 7 + 195 * X ^ 8 + 76 * X ^ 9 + 182 * X ^ 10 + 28 * X ^ 11 + 76 * X ^ 12 + 216 * X ^ 13 + 107 * X ^ 14 + 238 * X ^ 15 + 94 * X ^ 16 + 19 * X ^ 17 + 205 * X ^ 18 + 164 * X ^ 19 + 69 * X ^ 20
  have h14 : (AdjoinRoot.mk f r3) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (151 + 224 * X + 158 * X ^ 2 + 149 * X ^ 3 + 44 * X ^ 4 + 124 * X ^ 5 + 153 * X ^ 6 + 152 * X ^ 7 + 125 * X ^ 8 + 84 * X ^ 9 + 207 * X ^ 10 + 216 * X ^ 11 + 136 * X ^ 12 + 20 * X ^ 13 + 85 * X ^ 14 + 80 * X ^ 15 + 21 * X ^ 16 + 132 * X ^ 17 + 219 * X ^ 18 + 163 * X ^ 19) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 161 + 43 * X + 102 * X ^ 2 + 32 * X ^ 3 + 230 * X ^ 4 + 59 * X ^ 5 + 67 * X ^ 6 + 9 * X ^ 7 + 142 * X ^ 8 + 82 * X ^ 9 + 143 * X ^ 10 + 195 * X ^ 11 + 28 * X ^ 12 + 232 * X ^ 13 + 15 * X ^ 14 + 49 * X ^ 15 + 184 * X ^ 16 + 140 * X ^ 17 + 159 * X ^ 18 + 34 * X ^ 19 + 18 * X ^ 20
  have h28 : (AdjoinRoot.mk f r3) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (30 + 208 * X + 232 * X ^ 2 + 5 * X ^ 3 + 85 * X ^ 4 + 225 * X ^ 5 + 80 * X ^ 6 + 57 * X ^ 7 + 62 * X ^ 8 + 16 * X ^ 9 + 11 * X ^ 10 + 132 * X ^ 11 + 113 * X ^ 12 + 11 * X ^ 13 + 112 * X ^ 14 + 223 * X ^ 15 + 12 * X ^ 16 + 28 * X ^ 17 + 194 * X ^ 18 + 220 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 91 + 34 * X + 133 * X ^ 2 + 21 * X ^ 3 + 165 * X ^ 4 + 57 * X ^ 5 + 193 * X ^ 6 + 185 * X ^ 7 + 26 * X ^ 8 + 110 * X ^ 9 + 188 * X ^ 10 + 10 * X ^ 11 + 7 * X ^ 12 + 132 * X ^ 13 + 213 * X ^ 14 + 167 * X ^ 15 + 61 * X ^ 16 + 97 * X ^ 17 + 33 * X ^ 18 + 139 * X ^ 19 + 235 * X ^ 20
  have h29 : (AdjoinRoot.mk f r3) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r3 (139 + 16 * X + 43 * X ^ 2 + 80 * X ^ 3 + 192 * X ^ 4 + 151 * X ^ 5 + 234 * X ^ 6 + 65 * X ^ 7 + 91 * X ^ 8 + 59 * X ^ 9 + 17 * X ^ 10 + 30 * X ^ 11 + 157 * X ^ 12 + 100 * X ^ 13 + 146 * X ^ 15 + 133 * X ^ 16 + 93 * X ^ 17 + 101 * X ^ 18 + 140 * X ^ 19) t29 (by
      dsimp only [f, t28, r3, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 120 + 160 * X + 27 * X ^ 2 + 184 * X ^ 3 + 31 * X ^ 4 + 85 * X ^ 5 + X ^ 6 + 202 * X ^ 7 + 186 * X ^ 8 + 186 * X ^ 9 + 43 * X ^ 10 + 144 * X ^ 11 + 62 * X ^ 12 + X ^ 13 + 216 * X ^ 14 + 97 * X ^ 15 + 185 * X ^ 16 + 72 * X ^ 17 + 161 * X ^ 18 + 207 * X ^ 19 + 35 * X ^ 20
  have h58 : (AdjoinRoot.mk f r3) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (224 + 172 * X + 137 * X ^ 2 + 178 * X ^ 3 + 56 * X ^ 4 + 3 * X ^ 5 + 175 * X ^ 6 + 149 * X ^ 7 + 150 * X ^ 8 + 161 * X ^ 9 + 84 * X ^ 10 + 227 * X ^ 11 + 188 * X ^ 12 + 174 * X ^ 13 + 92 * X ^ 14 + 2 * X ^ 15 + 177 * X ^ 16 + 53 * X ^ 17 + 72 * X ^ 18 + 16 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 37 + 146 * X + 175 * X ^ 2 + 178 * X ^ 3 + 57 * X ^ 4 + 169 * X ^ 5 + 147 * X ^ 6 + 86 * X ^ 7 + 145 * X ^ 8 + 170 * X ^ 9 + 120 * X ^ 10 + 124 * X ^ 11 + 47 * X ^ 12 + 53 * X ^ 13 + 52 * X ^ 14 + 55 * X ^ 15 + 216 * X ^ 16 + 89 * X ^ 17 + 25 * X ^ 18 + 237 * X ^ 19 + 103 * X ^ 20
  have h59 : (AdjoinRoot.mk f r3) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r3 (80 + 109 * X + 107 * X ^ 2 + 73 * X ^ 3 + 122 * X ^ 4 + 90 * X ^ 5 + 170 * X ^ 6 + 41 * X ^ 7 + 58 * X ^ 8 + 197 * X ^ 9 + 237 * X ^ 10 + 143 * X ^ 11 + 58 * X ^ 12 + 159 * X ^ 13 + 83 * X ^ 14 + 128 * X ^ 15 + 181 * X ^ 16 + 216 * X ^ 17 + 19 * X ^ 18 + 166 * X ^ 19) t59 (by
      dsimp only [f, t58, r3, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 215 + 83 * X + 176 * X ^ 2 + 206 * X ^ 3 + 35 * X ^ 4 + 167 * X ^ 5 + 153 * X ^ 6 + 196 * X ^ 7 + 81 * X ^ 8 + 233 * X ^ 9 + 123 * X ^ 10 + 195 * X ^ 11 + 60 * X ^ 12 + 216 * X ^ 13 + 179 * X ^ 14 + 197 * X ^ 15 + 57 * X ^ 16 + 206 * X ^ 17 + 155 * X ^ 18 + 63 * X ^ 19 + 235 * X ^ 20
  have h118 : (AdjoinRoot.mk f r3) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (120 + 164 * X + 93 * X ^ 2 + 100 * X ^ 3 + 191 * X ^ 4 + 43 * X ^ 5 + 109 * X ^ 6 + 179 * X ^ 7 + 47 * X ^ 8 + 72 * X ^ 9 + 60 * X ^ 10 + 105 * X ^ 11 + 81 * X ^ 12 + 65 * X ^ 13 + 138 * X ^ 14 + 213 * X ^ 15 + 116 * X ^ 16 + 77 * X ^ 17 + 17 * X ^ 18 + 93 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 208 + 112 * X + 203 * X ^ 2 + 73 * X ^ 3 + 39 * X ^ 4 + 208 * X ^ 5 + 164 * X ^ 6 + 166 * X ^ 7 + 225 * X ^ 8 + 138 * X ^ 9 + 168 * X ^ 10 + 190 * X ^ 11 + 135 * X ^ 12 + 70 * X ^ 13 + 150 * X ^ 14 + 12 * X ^ 15 + 238 * X ^ 16 + 82 * X ^ 17 + 101 * X ^ 18 + 37 * X ^ 19 + 84 * X ^ 20
  have h119 : (AdjoinRoot.mk f r3) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r3 (49 + 211 * X + 50 * X ^ 2 + 21 * X ^ 3 + 72 * X ^ 4 + 37 * X ^ 5 + 117 * X ^ 6 + 28 * X ^ 7 + 220 * X ^ 8 + 163 * X ^ 9 + 58 * X ^ 10 + 196 * X ^ 11 + 175 * X ^ 12 + 41 * X ^ 13 + 11 * X ^ 14 + 65 * X ^ 15 + 171 * X ^ 16 + 234 * X ^ 17 + 187 * X ^ 18 + 22 * X ^ 19) t119 (by
      dsimp only [f, t118, r3, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 215 + 37 * X + 91 * X ^ 2 + 139 * X ^ 3 + 117 * X ^ 4 + 61 * X ^ 5 + 4 * X ^ 6 + 82 * X ^ 7 + 233 * X ^ 8 + 31 * X ^ 9 + 165 * X ^ 10 + 128 * X ^ 11 + 4 * X ^ 12 + 78 * X ^ 13 + 184 * X ^ 14 + 199 * X ^ 15 + 187 * X ^ 16 + 102 * X ^ 17 + 134 * X ^ 18 + 108 * X ^ 19 + 228 * X ^ 20
  have h238 : (AdjoinRoot.mk f r3) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (90 + 14 * X + 181 * X ^ 2 + 234 * X ^ 3 + 185 * X ^ 4 + 195 * X ^ 5 + 180 * X ^ 6 + 34 * X ^ 7 + 169 * X ^ 8 + 103 * X ^ 9 + 99 * X ^ 10 + 174 * X ^ 11 + 127 * X ^ 12 + 53 * X ^ 13 + 104 * X ^ 14 + 192 * X ^ 15 + 67 * X ^ 16 + 57 * X ^ 17 + 170 * X ^ 18 + 125 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r3) ^ 239 = AdjoinRoot.mk f r4 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r3 (130 + 193 * X + 67 * X ^ 2 + 190 * X ^ 3 + 95 * X ^ 4 + 181 * X ^ 5 + 106 * X ^ 6 + 154 * X ^ 7 + 65 * X ^ 8 + 233 * X ^ 9 + 58 * X ^ 10 + 214 * X ^ 11 + 128 * X ^ 12 + 24 * X ^ 13 + 26 * X ^ 14 + 83 * X ^ 15 + 115 * X ^ 16 + 221 * X ^ 17 + 186 * X ^ 18 + 180 * X ^ 19) r4 (by
      dsimp only [f, t238, r3, r4]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob4 :
    AdjoinRoot.mk f (X ^ (239 ^ 4)) = AdjoinRoot.mk f r4 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (3 + 1))) = _
  rw [show (239 ^ (3 + 1) : ℕ) = 239 ^ 3 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob3, step4]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime4 : IsCoprime f (X ^ (239 ^ 4) - X) := by
  refine coprime_of_remainder (r := r4 - X) ?_ ?_
  · simp only [map_sub, frob4]
  · refine ⟨7 + 160 * X + 81 * X ^ 2 + 152 * X ^ 3 + 231 * X ^ 4 + 14 * X ^ 5 + 149 * X ^ 6 + 138 * X ^ 7 + 46 * X ^ 8 + 139 * X ^ 9 + 136 * X ^ 10 + 199 * X ^ 11 + 134 * X ^ 12 + 140 * X ^ 13 + 154 * X ^ 14 + 173 * X ^ 15 + 200 * X ^ 16 + 117 * X ^ 17 + 77 * X ^ 18 + 107 * X ^ 19, 226 + 30 * X + 230 * X ^ 2 + 23 * X ^ 3 + 230 * X ^ 4 + 95 * X ^ 5 + 95 * X ^ 6 + 92 * X ^ 7 + 203 * X ^ 8 + 207 * X ^ 9 + 236 * X ^ 10 + 165 * X ^ 11 + 111 * X ^ 12 + 75 * X ^ 13 + 209 * X ^ 14 + 106 * X ^ 15 + 41 * X ^ 16 + 90 * X ^ 17 + 62 * X ^ 18 + 27 * X ^ 19 + 102 * X ^ 20, ?_⟩
    dsimp only [f, r4]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r5 : (ZMod 239)[X] :=
  95 + 108 * X + 147 * X ^ 2 + 190 * X ^ 3 + 194 * X ^ 4 + 17 * X ^ 5 + 141 * X ^ 6 + 85 * X ^ 7 + 190 * X ^ 8 + 60 * X ^ 9 + 202 * X ^ 10 + 128 * X ^ 11 + 125 * X ^ 12 + 211 * X ^ 13 + 70 * X ^ 14 + 118 * X ^ 15 + 56 * X ^ 16 + 207 * X ^ 17 + 195 * X ^ 18 + 132 * X ^ 19 + 183 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step5 :
    (AdjoinRoot.mk f r4) ^ 239 = AdjoinRoot.mk f r5 := by
  have h1 : (AdjoinRoot.mk f r4) ^ 1 = AdjoinRoot.mk f r4 := pow_one _
  let t2 : (ZMod 239)[X] := 170 + 167 * X + 13 * X ^ 3 + 177 * X ^ 4 + 168 * X ^ 5 + 232 * X ^ 6 + 193 * X ^ 7 + 47 * X ^ 8 + 122 * X ^ 9 + 68 * X ^ 10 + 41 * X ^ 11 + 144 * X ^ 12 + 212 * X ^ 13 + 169 * X ^ 14 + 88 * X ^ 15 + 77 * X ^ 16 + 70 * X ^ 17 + 138 * X ^ 18 + 94 * X ^ 19 + 38 * X ^ 20
  have h2 : (AdjoinRoot.mk f r4) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r4 r4 (129 + 153 * X + 196 * X ^ 2 + 49 * X ^ 3 + 20 * X ^ 4 + 27 * X ^ 5 + 20 * X ^ 6 + 191 * X ^ 7 + 187 * X ^ 8 + 97 * X ^ 9 + 100 * X ^ 10 + 153 * X ^ 11 + 104 * X ^ 12 + 81 * X ^ 13 + 127 * X ^ 14 + 224 * X ^ 15 + 127 * X ^ 16 + 209 * X ^ 17 + 30 * X ^ 18 + 220 * X ^ 19) t2 (by
      dsimp only [f, r4, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 215 + 59 * X + 201 * X ^ 2 + 182 * X ^ 3 + 205 * X ^ 4 + 24 * X ^ 5 + 143 * X ^ 6 + 189 * X ^ 7 + 84 * X ^ 8 + 21 * X ^ 9 + 59 * X ^ 10 + 217 * X ^ 11 + 147 * X ^ 12 + 231 * X ^ 13 + 87 * X ^ 14 + 121 * X ^ 15 + 176 * X ^ 16 + 44 * X ^ 17 + 182 * X ^ 18 + 132 * X ^ 19 + 81 * X ^ 20
  have h3 : (AdjoinRoot.mk f r4) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r4 (121 + 162 * X + 116 * X ^ 2 + 89 * X ^ 3 + 236 * X ^ 4 + 190 * X ^ 5 + 160 * X ^ 6 + 108 * X ^ 7 + 63 * X ^ 8 + 93 * X ^ 9 + 13 * X ^ 10 + 188 * X ^ 11 + 78 * X ^ 12 + 112 * X ^ 13 + 39 * X ^ 14 + 81 * X ^ 16 + 5 * X ^ 17 + 145 * X ^ 18 + 7 * X ^ 19) t3 (by
      dsimp only [f, t2, r4, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 170 + 182 * X + 141 * X ^ 2 + 56 * X ^ 3 + 227 * X ^ 4 + 69 * X ^ 5 + 146 * X ^ 6 + 119 * X ^ 8 + 145 * X ^ 9 + 124 * X ^ 10 + 143 * X ^ 11 + 13 * X ^ 12 + 113 * X ^ 13 + 75 * X ^ 14 + 115 * X ^ 15 + 23 * X ^ 16 + 69 * X ^ 17 + 82 * X ^ 18 + 141 * X ^ 19 + 145 * X ^ 20
  have h6 : (AdjoinRoot.mk f r4) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (65 + 61 * X + 12 * X ^ 2 + 193 * X ^ 3 + 232 * X ^ 4 + 23 * X ^ 5 + 27 * X ^ 6 + 134 * X ^ 7 + 238 * X ^ 8 + 218 * X ^ 9 + 159 * X ^ 10 + 44 * X ^ 11 + 40 * X ^ 12 + 232 * X ^ 13 + 80 * X ^ 14 + 180 * X ^ 15 + 176 * X ^ 16 + 135 * X ^ 17 + 218 * X ^ 18 + 108 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 37 + 125 * X + 9 * X ^ 2 + 66 * X ^ 3 + 4 * X ^ 4 + 147 * X ^ 5 + 23 * X ^ 6 + 86 * X ^ 7 + 180 * X ^ 8 + 106 * X ^ 9 + 16 * X ^ 10 + 71 * X ^ 11 + 198 * X ^ 12 + 78 * X ^ 13 + 153 * X ^ 14 + 177 * X ^ 15 + 8 * X ^ 16 + 153 * X ^ 17 + 100 * X ^ 18 + 150 * X ^ 20
  have h7 : (AdjoinRoot.mk f r4) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r4 (113 + 198 * X + 202 * X ^ 2 + 112 * X ^ 3 + 135 * X ^ 4 + 184 * X ^ 5 + 105 * X ^ 6 + 178 * X ^ 7 + 53 * X ^ 8 + 114 * X ^ 9 + 116 * X ^ 10 + 53 * X ^ 11 + 87 * X ^ 12 + 42 * X ^ 13 + 31 * X ^ 14 + 26 * X ^ 15 + 76 * X ^ 16 + 137 * X ^ 17 + 158 * X ^ 18 + 33 * X ^ 19) t7 (by
      dsimp only [f, t6, r4, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 67 + 179 * X + 98 * X ^ 2 + 29 * X ^ 3 + 43 * X ^ 4 + 206 * X ^ 5 + 117 * X ^ 6 + 24 * X ^ 7 + 94 * X ^ 8 + 192 * X ^ 9 + X ^ 10 + 72 * X ^ 11 + 23 * X ^ 12 + 160 * X ^ 13 + 11 * X ^ 14 + 216 * X ^ 15 + 96 * X ^ 16 + 169 * X ^ 17 + 232 * X ^ 18 + 144 * X ^ 19 + 236 * X ^ 20
  have h14 : (AdjoinRoot.mk f r4) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (159 + 201 * X + 47 * X ^ 2 + 53 * X ^ 3 + 73 * X ^ 4 + 216 * X ^ 5 + 74 * X ^ 6 + 73 * X ^ 7 + 146 * X ^ 8 + 59 * X ^ 9 + 38 * X ^ 10 + 115 * X ^ 11 + 68 * X ^ 12 + 44 * X ^ 13 + 232 * X ^ 14 + 178 * X ^ 15 + 157 * X ^ 16 + 166 * X ^ 17 + 126 * X ^ 18 + 34 * X ^ 19) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 235 + 100 * X + 108 * X ^ 2 + 123 * X ^ 3 + 55 * X ^ 4 + 162 * X ^ 5 + 31 * X ^ 6 + 151 * X ^ 7 + 104 * X ^ 8 + 187 * X ^ 9 + 104 * X ^ 10 + 9 * X ^ 11 + 40 * X ^ 12 + 131 * X ^ 13 + 17 * X ^ 14 + 132 * X ^ 15 + 114 * X ^ 16 + 30 * X ^ 17 + 195 * X ^ 18 + 161 * X ^ 19 + 109 * X ^ 20
  have h28 : (AdjoinRoot.mk f r4) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (123 + 96 * X + 152 * X ^ 2 + 164 * X ^ 3 + 79 * X ^ 4 + 182 * X ^ 5 + 61 * X ^ 6 + 128 * X ^ 7 + 188 * X ^ 8 + 231 * X ^ 9 + 9 * X ^ 10 + 91 * X ^ 11 + 211 * X ^ 12 + 174 * X ^ 13 + 208 * X ^ 14 + 109 * X ^ 15 + 63 * X ^ 16 + 147 * X ^ 17 + 41 * X ^ 18 + 9 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 32 + 37 * X + 13 * X ^ 2 + 45 * X ^ 3 + 20 * X ^ 4 + 203 * X ^ 5 + 172 * X ^ 6 + 63 * X ^ 7 + 26 * X ^ 8 + 131 * X ^ 9 + 89 * X ^ 10 + 167 * X ^ 11 + X ^ 12 + 164 * X ^ 13 + 144 * X ^ 14 + 24 * X ^ 15 + 226 * X ^ 16 + 111 * X ^ 17 + 94 * X ^ 18 + 115 * X ^ 19 + 21 * X ^ 20
  have h29 : (AdjoinRoot.mk f r4) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r4 (148 + 186 * X + 85 * X ^ 2 + 26 * X ^ 3 + 17 * X ^ 4 + 211 * X ^ 5 + 14 * X ^ 6 + 55 * X ^ 7 + 73 * X ^ 8 + 129 * X ^ 9 + 52 * X ^ 10 + 127 * X ^ 11 + 126 * X ^ 12 + 167 * X ^ 13 + 98 * X ^ 14 + 20 * X ^ 15 + 135 * X ^ 16 + 17 * X ^ 17 + 144 * X ^ 18 + 127 * X ^ 19) t29 (by
      dsimp only [f, t28, r4, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 231 + 54 * X + 209 * X ^ 2 + 75 * X ^ 3 + 213 * X ^ 4 + 171 * X ^ 5 + 94 * X ^ 6 + 83 * X ^ 7 + 196 * X ^ 8 + 225 * X ^ 9 + 234 * X ^ 10 + 204 * X ^ 11 + 37 * X ^ 12 + 127 * X ^ 13 + 52 * X ^ 14 + 157 * X ^ 15 + 230 * X ^ 16 + 83 * X ^ 17 + 145 * X ^ 19 + 52 * X ^ 20
  have h58 : (AdjoinRoot.mk f r4) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (104 + 112 * X + 161 * X ^ 2 + 17 * X ^ 3 + 57 * X ^ 4 + 70 * X ^ 5 + 113 * X ^ 6 + 26 * X ^ 7 + 42 * X ^ 8 + 148 * X ^ 9 + 75 * X ^ 10 + 99 * X ^ 11 + 197 * X ^ 12 + 218 * X ^ 13 + 88 * X ^ 14 + 182 * X ^ 15 + 39 * X ^ 16 + 183 * X ^ 17 + 180 * X ^ 18 + 202 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 85 + 129 * X + 50 * X ^ 2 + 8 * X ^ 3 + 201 * X ^ 4 + 151 * X ^ 5 + 127 * X ^ 6 + 211 * X ^ 7 + 135 * X ^ 8 + 121 * X ^ 9 + 14 * X ^ 10 + 8 * X ^ 11 + 130 * X ^ 12 + 71 * X ^ 13 + 45 * X ^ 14 + 156 * X ^ 15 + 104 * X ^ 16 + 179 * X ^ 17 + 190 * X ^ 18 + 128 * X ^ 19 + 229 * X ^ 20
  have h59 : (AdjoinRoot.mk f r4) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r4 (66 + 168 * X + 153 * X ^ 2 + 165 * X ^ 3 + 103 * X ^ 4 + 114 * X ^ 5 + 26 * X ^ 6 + 105 * X ^ 7 + 225 * X ^ 8 + 97 * X ^ 9 + 94 * X ^ 10 + 9 * X ^ 11 + 237 * X ^ 12 + 236 * X ^ 13 + 60 * X ^ 14 + 199 * X ^ 15 + 3 * X ^ 16 + 201 * X ^ 17 + 25 * X ^ 18 + 236 * X ^ 19) t59 (by
      dsimp only [f, t58, r4, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 10 + 24 * X + 163 * X ^ 2 + 15 * X ^ 3 + 217 * X ^ 4 + 59 * X ^ 5 + 103 * X ^ 7 + 111 * X ^ 8 + 126 * X ^ 9 + 220 * X ^ 10 + 156 * X ^ 11 + 236 * X ^ 12 + 46 * X ^ 13 + 205 * X ^ 14 + 21 * X ^ 15 + 152 * X ^ 16 + 37 * X ^ 17 + 122 * X ^ 18 + 152 * X ^ 19 + 184 * X ^ 20
  have h118 : (AdjoinRoot.mk f r4) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (49 + 66 * X + 159 * X ^ 2 + 25 * X ^ 3 + 58 * X ^ 4 + 78 * X ^ 5 + 155 * X ^ 6 + 113 * X ^ 7 + 133 * X ^ 8 + 119 * X ^ 9 + 157 * X ^ 10 + 80 * X ^ 11 + 203 * X ^ 12 + 123 * X ^ 13 + 109 * X ^ 14 + 30 * X ^ 15 + 82 * X ^ 16 + 223 * X ^ 17 + 60 * X ^ 18 + 100 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 199 + 179 * X + 18 * X ^ 2 + 25 * X ^ 3 + 37 * X ^ 4 + 151 * X ^ 5 + 81 * X ^ 6 + 53 * X ^ 7 + 53 * X ^ 8 + 169 * X ^ 9 + 30 * X ^ 10 + 121 * X ^ 11 + 150 * X ^ 12 + 160 * X ^ 13 + 226 * X ^ 14 + 159 * X ^ 15 + 41 * X ^ 16 + 24 * X ^ 17 + 139 * X ^ 18 + 153 * X ^ 19 + 48 * X ^ 20
  have h119 : (AdjoinRoot.mk f r4) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r4 (91 + 139 * X + 23 * X ^ 2 + 42 * X ^ 3 + 59 * X ^ 4 + 38 * X ^ 5 + 150 * X ^ 6 + 143 * X ^ 7 + 99 * X ^ 8 + 136 * X ^ 9 + 114 * X ^ 10 + 144 * X ^ 11 + 164 * X ^ 12 + 35 * X ^ 13 + 44 * X ^ 14 + 237 * X ^ 15 + 3 * X ^ 16 + 158 * X ^ 17 + 110 * X ^ 18 + 210 * X ^ 19) t119 (by
      dsimp only [f, t118, r4, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 199 + 128 * X + 83 * X ^ 2 + 109 * X ^ 3 + 217 * X ^ 4 + 166 * X ^ 5 + 122 * X ^ 6 + 101 * X ^ 7 + 7 * X ^ 8 + 32 * X ^ 9 + 188 * X ^ 11 + 11 * X ^ 12 + 51 * X ^ 13 + 130 * X ^ 14 + 32 * X ^ 15 + 178 * X ^ 16 + 43 * X ^ 17 + 21 * X ^ 18 + 132 * X ^ 19 + 64 * X ^ 20
  have h238 : (AdjoinRoot.mk f r4) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (219 + 10 * X + 163 * X ^ 2 + 111 * X ^ 3 + 237 * X ^ 4 + 32 * X ^ 5 + 95 * X ^ 6 + 142 * X ^ 7 + 87 * X ^ 8 + 15 * X ^ 9 + 12 * X ^ 10 + 225 * X ^ 11 + 206 * X ^ 12 + 2 * X ^ 13 + 132 * X ^ 14 + 32 * X ^ 15 + 89 * X ^ 16 + 191 * X ^ 17 + 198 * X ^ 18 + 153 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r4) ^ 239 = AdjoinRoot.mk f r5 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r4 (52 + 38 * X + 166 * X ^ 2 + 58 * X ^ 3 + 157 * X ^ 4 + 120 * X ^ 5 + 31 * X ^ 6 + 177 * X ^ 7 + 51 * X ^ 8 + 125 * X ^ 9 + 195 * X ^ 10 + 142 * X ^ 11 + 46 * X ^ 12 + 134 * X ^ 13 + 234 * X ^ 14 + 224 * X ^ 15 + 126 * X ^ 16 + 67 * X ^ 17 + 148 * X ^ 18 + 125 * X ^ 19) r5 (by
      dsimp only [f, t238, r4, r5]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob5 :
    AdjoinRoot.mk f (X ^ (239 ^ 5)) = AdjoinRoot.mk f r5 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (4 + 1))) = _
  rw [show (239 ^ (4 + 1) : ℕ) = 239 ^ 4 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob4, step5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime5 : IsCoprime f (X ^ (239 ^ 5) - X) := by
  refine coprime_of_remainder (r := r5 - X) ?_ ?_
  · simp only [map_sub, frob5]
  · refine ⟨80 + 184 * X + 153 * X ^ 2 + 6 * X ^ 3 + 5 * X ^ 4 + 24 * X ^ 5 + 199 * X ^ 6 + 8 * X ^ 7 + 183 * X ^ 8 + 152 * X ^ 9 + 126 * X ^ 10 + 9 * X ^ 11 + 18 * X ^ 12 + 90 * X ^ 13 + 104 * X ^ 14 + 136 * X ^ 15 + 228 * X ^ 16 + 32 * X ^ 17 + 96 * X ^ 18 + 92 * X ^ 19, 59 + 67 * X + 225 * X ^ 2 + 8 * X ^ 3 + 105 * X ^ 4 + 163 * X ^ 5 + 64 * X ^ 6 + 178 * X ^ 7 + 177 * X ^ 8 + 166 * X ^ 9 + 95 * X ^ 10 + 213 * X ^ 11 + 228 * X ^ 12 + 30 * X ^ 13 + 51 * X ^ 14 + 143 * X ^ 15 + 75 * X ^ 16 + 161 * X ^ 17 + 203 * X ^ 18 + 34 * X ^ 19 + 87 * X ^ 20, ?_⟩
    dsimp only [f, r5]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r6 : (ZMod 239)[X] :=
  202 + 22 * X + 56 * X ^ 2 + 236 * X ^ 3 + 79 * X ^ 4 + 100 * X ^ 5 + 159 * X ^ 6 + 22 * X ^ 7 + 177 * X ^ 8 + 158 * X ^ 9 + 82 * X ^ 10 + 231 * X ^ 11 + 39 * X ^ 12 + 24 * X ^ 13 + 230 * X ^ 14 + 96 * X ^ 15 + 96 * X ^ 16 + 206 * X ^ 18 + 162 * X ^ 19 + 22 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step6 :
    (AdjoinRoot.mk f r5) ^ 239 = AdjoinRoot.mk f r6 := by
  have h1 : (AdjoinRoot.mk f r5) ^ 1 = AdjoinRoot.mk f r5 := pow_one _
  let t2 : (ZMod 239)[X] := 141 + 6 * X + 102 * X ^ 2 + 179 * X ^ 3 + 121 * X ^ 4 + 58 * X ^ 5 + 83 * X ^ 6 + 215 * X ^ 7 + 71 * X ^ 8 + 178 * X ^ 9 + 32 * X ^ 10 + 200 * X ^ 11 + 235 * X ^ 12 + 216 * X ^ 13 + 8 * X ^ 14 + 189 * X ^ 15 + 8 * X ^ 16 + 223 * X ^ 17 + 96 * X ^ 18 + 232 * X ^ 19 + 146 * X ^ 20
  have h2 : (AdjoinRoot.mk f r5) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r5 r5 (119 + 175 * X + 33 * X ^ 2 + 197 * X ^ 3 + 168 * X ^ 4 + 81 * X ^ 5 + 180 * X ^ 6 + 127 * X ^ 7 + 91 * X ^ 8 + 135 * X ^ 9 + 232 * X ^ 10 + 237 * X ^ 11 + 190 * X ^ 12 + 79 * X ^ 13 + 141 * X ^ 14 + 108 * X ^ 15 + 192 * X ^ 16 + 54 * X ^ 17 + 29 * X ^ 18 + 29 * X ^ 19) t2 (by
      dsimp only [f, r5, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 184 + 41 * X + 95 * X ^ 2 + 4 * X ^ 3 + 41 * X ^ 4 + 54 * X ^ 5 + 157 * X ^ 6 + 3 * X ^ 7 + 210 * X ^ 8 + 18 * X ^ 9 + 53 * X ^ 10 + 130 * X ^ 11 + 109 * X ^ 12 + 70 * X ^ 13 + 165 * X ^ 14 + 199 * X ^ 15 + 136 * X ^ 16 + 213 * X ^ 17 + 97 * X ^ 18 + 152 * X ^ 19 + 132 * X ^ 20
  have h3 : (AdjoinRoot.mk f r5) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r5 (40 + 114 * X + 119 * X ^ 2 + 143 * X ^ 3 + 12 * X ^ 4 + 95 * X ^ 5 + 177 * X ^ 6 + 127 * X ^ 7 + 53 * X ^ 8 + 3 * X ^ 9 + 89 * X ^ 10 + 213 * X ^ 11 + 72 * X ^ 12 + 58 * X ^ 13 + 175 * X ^ 14 + 74 * X ^ 15 + 221 * X ^ 16 + 57 * X ^ 17 + 190 * X ^ 18 + 189 * X ^ 19) t3 (by
      dsimp only [f, t2, r5, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 86 + 126 * X + 200 * X ^ 2 + 127 * X ^ 3 + 199 * X ^ 4 + 73 * X ^ 5 + 25 * X ^ 6 + 85 * X ^ 7 + 9 * X ^ 8 + 180 * X ^ 9 + 130 * X ^ 10 + 189 * X ^ 11 + 30 * X ^ 12 + 114 * X ^ 13 + 198 * X ^ 14 + 220 * X ^ 15 + 72 * X ^ 16 + 131 * X ^ 17 + 126 * X ^ 18 + 22 * X ^ 19 + 179 * X ^ 20
  have h6 : (AdjoinRoot.mk f r5) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (72 + 185 * X + 95 * X ^ 2 + 96 * X ^ 3 + 4 * X ^ 4 + 195 * X ^ 5 + 74 * X ^ 6 + 77 * X ^ 7 + 59 * X ^ 8 + 154 * X ^ 9 + 191 * X ^ 10 + 108 * X ^ 11 + 9 * X ^ 12 + 22 * X ^ 13 + 143 * X ^ 14 + 127 * X ^ 15 + 87 * X ^ 16 + X ^ 17 + 186 * X ^ 18 + 216 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 208 + 132 * X + 17 * X ^ 2 + 179 * X ^ 3 + 28 * X ^ 4 + 33 * X ^ 5 + 26 * X ^ 6 + 54 * X ^ 7 + 63 * X ^ 8 + 171 * X ^ 9 + 187 * X ^ 10 + 108 * X ^ 11 + 209 * X ^ 12 + 223 * X ^ 13 + 130 * X ^ 14 + 40 * X ^ 15 + 226 * X ^ 16 + 230 * X ^ 17 + 187 * X ^ 18 + 215 * X ^ 19 + 59 * X ^ 20
  have h7 : (AdjoinRoot.mk f r5) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r5 (2 + 216 * X + 115 * X ^ 2 + 97 * X ^ 3 + 156 * X ^ 4 + 196 * X ^ 5 + 119 * X ^ 6 + 120 * X ^ 7 + 152 * X ^ 8 + 189 * X ^ 9 + 122 * X ^ 10 + 35 * X ^ 11 + 34 * X ^ 12 + 15 * X ^ 13 + 113 * X ^ 14 + 50 * X ^ 15 + 52 * X ^ 16 + 45 * X ^ 17 + 10 * X ^ 18 + 14 * X ^ 19) t7 (by
      dsimp only [f, t6, r5, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 168 + 68 * X + 55 * X ^ 2 + 60 * X ^ 3 + 3 * X ^ 4 + 171 * X ^ 5 + 99 * X ^ 6 + 7 * X ^ 7 + 234 * X ^ 8 + 139 * X ^ 9 + 185 * X ^ 10 + 117 * X ^ 11 + 213 * X ^ 12 + 212 * X ^ 13 + 6 * X ^ 14 + 73 * X ^ 15 + 75 * X ^ 16 + 189 * X ^ 17 + 168 * X ^ 18 + 210 * X ^ 19 + 152 * X ^ 20
  have h14 : (AdjoinRoot.mk f r5) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (104 + 31 * X + 134 * X ^ 2 + 109 * X ^ 3 + 203 * X ^ 4 + 50 * X ^ 5 + 93 * X ^ 6 + 233 * X ^ 7 + 172 * X ^ 8 + 112 * X ^ 9 + 202 * X ^ 10 + 34 * X ^ 11 + 151 * X ^ 12 + 230 * X ^ 13 + 140 * X ^ 14 + 88 * X ^ 15 + 49 * X ^ 16 + 184 * X ^ 17 + 227 * X ^ 18 + 135 * X ^ 19) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 135 + 16 * X + 98 * X ^ 2 + 124 * X ^ 3 + 164 * X ^ 4 + 152 * X ^ 5 + 28 * X ^ 6 + 155 * X ^ 7 + 77 * X ^ 8 + 168 * X ^ 9 + 39 * X ^ 10 + 118 * X ^ 11 + 99 * X ^ 12 + 11 * X ^ 13 + 173 * X ^ 14 + 47 * X ^ 15 + 78 * X ^ 16 + 99 * X ^ 17 + 164 * X ^ 18 + 149 * X ^ 19 + 103 * X ^ 20
  have h28 : (AdjoinRoot.mk f r5) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (185 + 230 * X + 27 * X ^ 2 + 210 * X ^ 3 + 22 * X ^ 4 + 26 * X ^ 5 + 85 * X ^ 6 + 164 * X ^ 7 + 63 * X ^ 8 + 177 * X ^ 9 + 18 * X ^ 10 + 100 * X ^ 11 + 227 * X ^ 12 + 233 * X ^ 13 + 24 * X ^ 14 + 84 * X ^ 15 + 113 * X ^ 16 + 104 * X ^ 17 + 156 * X ^ 18 + 160 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 59 + 22 * X + 198 * X ^ 2 + 171 * X ^ 3 + 13 * X ^ 4 + 226 * X ^ 5 + 149 * X ^ 6 + X ^ 7 + 43 * X ^ 8 + 159 * X ^ 9 + 201 * X ^ 10 + 132 * X ^ 11 + 207 * X ^ 12 + 84 * X ^ 13 + 4 * X ^ 14 + 55 * X ^ 15 + 175 * X ^ 16 + 155 * X ^ 17 + 82 * X ^ 18 + 188 * X ^ 19 + 178 * X ^ 20
  have h29 : (AdjoinRoot.mk f r5) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r5 (60 + 81 * X + 133 * X ^ 2 + 82 * X ^ 3 + 199 * X ^ 4 + 120 * X ^ 5 + 110 * X ^ 6 + 26 * X ^ 7 + 17 * X ^ 8 + 209 * X ^ 9 + 127 * X ^ 10 + 4 * X ^ 11 + 150 * X ^ 12 + 59 * X ^ 13 + 151 * X ^ 14 + 232 * X ^ 15 + 164 * X ^ 16 + 113 * X ^ 17 + 16 * X ^ 18 + 207 * X ^ 19) t29 (by
      dsimp only [f, t28, r5, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 104 + 235 * X + 153 * X ^ 2 + 125 * X ^ 3 + 41 * X ^ 4 + 126 * X ^ 5 + 223 * X ^ 6 + 227 * X ^ 7 + 223 * X ^ 8 + 45 * X ^ 9 + 145 * X ^ 10 + 181 * X ^ 11 + 48 * X ^ 12 + 52 * X ^ 13 + 71 * X ^ 14 + 176 * X ^ 15 + 25 * X ^ 16 + 69 * X ^ 17 + 113 * X ^ 18 + 103 * X ^ 19 + 26 * X ^ 20
  have h58 : (AdjoinRoot.mk f r5) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (55 + 61 * X + 82 * X ^ 2 + 237 * X ^ 3 + 132 * X ^ 4 + 112 * X ^ 5 + 197 * X ^ 6 + 104 * X ^ 7 + 32 * X ^ 8 + 113 * X ^ 9 + 126 * X ^ 10 + 43 * X ^ 11 + 19 * X ^ 12 + 215 * X ^ 13 + 12 * X ^ 14 + 41 * X ^ 15 + 179 * X ^ 16 + 45 * X ^ 17 + 34 * X ^ 18 + 136 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 180 + 108 * X + 87 * X ^ 2 + 103 * X ^ 3 + 101 * X ^ 4 + 147 * X ^ 5 + 37 * X ^ 6 + 226 * X ^ 7 + 66 * X ^ 8 + 193 * X ^ 10 + 221 * X ^ 11 + 157 * X ^ 12 + 148 * X ^ 13 + 175 * X ^ 14 + 70 * X ^ 15 + 186 * X ^ 16 + 208 * X ^ 17 + 204 * X ^ 18 + 171 * X ^ 19 + 38 * X ^ 20
  have h59 : (AdjoinRoot.mk f r5) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r5 (179 + 169 * X + 184 * X ^ 2 + 35 * X ^ 3 + 178 * X ^ 4 + 68 * X ^ 5 + 225 * X ^ 6 + 106 * X ^ 7 + 179 * X ^ 8 + 186 * X ^ 9 + 224 * X ^ 10 + 23 * X ^ 11 + 106 * X ^ 12 + 230 * X ^ 13 + 45 * X ^ 14 + 64 * X ^ 16 + 182 * X ^ 17 + 99 * X ^ 18 + 217 * X ^ 19) t59 (by
      dsimp only [f, t58, r5, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 117 + 206 * X + 119 * X ^ 2 + 214 * X ^ 3 + 28 * X ^ 4 + 161 * X ^ 5 + 96 * X ^ 6 + 117 * X ^ 7 + 17 * X ^ 8 + 205 * X ^ 9 + 103 * X ^ 10 + 140 * X ^ 11 + 68 * X ^ 12 + 135 * X ^ 13 + 229 * X ^ 14 + 18 * X ^ 15 + 29 * X ^ 16 + 11 * X ^ 17 + 145 * X ^ 18 + 44 * X ^ 19 + 222 * X ^ 20
  have h118 : (AdjoinRoot.mk f r5) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (163 + 79 * X + 90 * X ^ 2 + 102 * X ^ 3 + 59 * X ^ 4 + 79 * X ^ 5 + 35 * X ^ 6 + 83 * X ^ 7 + 222 * X ^ 8 + 88 * X ^ 9 + 50 * X ^ 10 + 118 * X ^ 11 + 60 * X ^ 12 + 204 * X ^ 13 + 128 * X ^ 14 + 205 * X ^ 15 + 196 * X ^ 16 + 18 * X ^ 17 + 113 * X ^ 18 + 10 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 48 + 76 * X + 3 * X ^ 2 + 169 * X ^ 3 + 146 * X ^ 4 + 203 * X ^ 5 + 223 * X ^ 6 + 33 * X ^ 7 + 203 * X ^ 8 + 187 * X ^ 9 + 54 * X ^ 10 + 2 * X ^ 11 + 225 * X ^ 12 + 134 * X ^ 13 + 15 * X ^ 14 + 190 * X ^ 15 + 141 * X ^ 16 + 10 * X ^ 17 + 96 * X ^ 18 + 45 * X ^ 19 + 6 * X ^ 20
  have h119 : (AdjoinRoot.mk f r5) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r5 (37 + 224 * X + 217 * X ^ 2 + 220 * X ^ 3 + 93 * X ^ 4 + 237 * X ^ 5 + 235 * X ^ 6 + 178 * X ^ 7 + 139 * X ^ 8 + 64 * X ^ 9 + 52 * X ^ 10 + 207 * X ^ 11 + 150 * X ^ 12 + 92 * X ^ 13 + 211 * X ^ 14 + 196 * X ^ 15 + 66 * X ^ 16 + 132 * X ^ 17 + 15 * X ^ 18 + 235 * X ^ 19) t119 (by
      dsimp only [f, t118, r5, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 45 + 198 * X + 123 * X ^ 2 + 212 * X ^ 3 + 163 * X ^ 4 + 156 * X ^ 5 + 210 * X ^ 6 + 11 * X ^ 7 + 12 * X ^ 8 + 100 * X ^ 9 + 90 * X ^ 10 + 164 * X ^ 11 + 94 * X ^ 12 + 207 * X ^ 13 + 77 * X ^ 14 + 82 * X ^ 15 + 163 * X ^ 16 + 162 * X ^ 17 + 184 * X ^ 18 + 211 * X ^ 19 + 235 * X ^ 20
  have h238 : (AdjoinRoot.mk f r5) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (22 + 221 * X + 35 * X ^ 2 + 219 * X ^ 3 + 196 * X ^ 4 + 119 * X ^ 5 + 197 * X ^ 6 + 121 * X ^ 7 + 171 * X ^ 8 + 64 * X ^ 9 + 178 * X ^ 10 + 19 * X ^ 11 + 15 * X ^ 12 + 117 * X ^ 13 + 73 * X ^ 14 + 36 * X ^ 15 + 30 * X ^ 16 + 62 * X ^ 17 + 97 * X ^ 18 + 36 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r5) ^ 239 = AdjoinRoot.mk f r6 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r5 (64 + 149 * X + 27 * X ^ 2 + 116 * X ^ 3 + 157 * X ^ 4 + 64 * X ^ 5 + 230 * X ^ 6 + 218 * X ^ 7 + 161 * X ^ 8 + 149 * X ^ 9 + 130 * X ^ 10 + 236 * X ^ 11 + 135 * X ^ 12 + 11 * X ^ 13 + 145 * X ^ 14 + 203 * X ^ 15 + 35 * X ^ 16 + 43 * X ^ 17 + 169 * X ^ 18 + 224 * X ^ 19) r6 (by
      dsimp only [f, t238, r5, r6]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob6 :
    AdjoinRoot.mk f (X ^ (239 ^ 6)) = AdjoinRoot.mk f r6 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (5 + 1))) = _
  rw [show (239 ^ (5 + 1) : ℕ) = 239 ^ 5 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob5, step6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime6 : IsCoprime f (X ^ (239 ^ 6) - X) := by
  refine coprime_of_remainder (r := r6 - X) ?_ ?_
  · simp only [map_sub, frob6]
  · refine ⟨134 + 169 * X + 112 * X ^ 2 + 6 * X ^ 3 + 14 * X ^ 4 + 69 * X ^ 5 + 114 * X ^ 6 + 190 * X ^ 7 + 233 * X ^ 8 + 161 * X ^ 9 + 178 * X ^ 10 + 197 * X ^ 11 + 53 * X ^ 12 + 78 * X ^ 13 + 97 * X ^ 14 + 228 * X ^ 15 + 238 * X ^ 16 + 216 * X ^ 17 + 154 * X ^ 18 + 224 * X ^ 19, 181 + 23 * X + 79 * X ^ 2 + 3 * X ^ 3 + 146 * X ^ 4 + 150 * X ^ 5 + 50 * X ^ 6 + 164 * X ^ 7 + 39 * X ^ 8 + 165 * X ^ 9 + 130 * X ^ 10 + 3 * X ^ 11 + 177 * X ^ 12 + 123 * X ^ 13 + 112 * X ^ 14 + 177 * X ^ 15 + 138 * X ^ 16 + 168 * X ^ 17 + 66 * X ^ 18 + 59 * X ^ 19 + 55 * X ^ 20, ?_⟩
    dsimp only [f, r6]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r7 : (ZMod 239)[X] :=
  191 + 61 * X + 112 * X ^ 2 + 205 * X ^ 3 + 47 * X ^ 4 + 95 * X ^ 5 + 47 * X ^ 6 + 201 * X ^ 7 + 116 * X ^ 8 + 225 * X ^ 9 + 116 * X ^ 10 + 84 * X ^ 11 + 105 * X ^ 12 + 39 * X ^ 13 + 46 * X ^ 14 + 69 * X ^ 15 + 91 * X ^ 16 + 111 * X ^ 17 + 97 * X ^ 18 + 203 * X ^ 19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step7 :
    (AdjoinRoot.mk f r6) ^ 239 = AdjoinRoot.mk f r7 := by
  have h1 : (AdjoinRoot.mk f r6) ^ 1 = AdjoinRoot.mk f r6 := pow_one _
  let t2 : (ZMod 239)[X] := 90 + 151 * X + 130 * X ^ 2 + 131 * X ^ 3 + 109 * X ^ 4 + 142 * X ^ 5 + 17 * X ^ 6 + 112 * X ^ 7 + 145 * X ^ 8 + 39 * X ^ 9 + 152 * X ^ 10 + 30 * X ^ 11 + 89 * X ^ 12 + 188 * X ^ 13 + 159 * X ^ 14 + 193 * X ^ 15 + 210 * X ^ 16 + 169 * X ^ 17 + 51 * X ^ 18 + 116 * X ^ 19 + 224 * X ^ 20
  have h2 : (AdjoinRoot.mk f r6) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r6 r6 (203 + 144 * X + 225 * X ^ 2 + 148 * X ^ 3 + 209 * X ^ 4 + 20 * X ^ 5 + 72 * X ^ 6 + 183 * X ^ 7 + 110 * X ^ 8 + 22 * X ^ 9 + 115 * X ^ 10 + 3 * X ^ 11 + 69 * X ^ 12 + 101 * X ^ 13 + 42 * X ^ 14 + 180 * X ^ 15 + 221 * X ^ 16 + 125 * X ^ 17 + 163 * X ^ 18 + 6 * X ^ 19) t2 (by
      dsimp only [f, r6, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 227 + 194 * X + 45 * X ^ 2 + 16 * X ^ 3 + 143 * X ^ 4 + 201 * X ^ 5 + 51 * X ^ 6 + 177 * X ^ 7 + 176 * X ^ 8 + 26 * X ^ 9 + 41 * X ^ 10 + 25 * X ^ 11 + 218 * X ^ 12 + 206 * X ^ 13 + 75 * X ^ 14 + 232 * X ^ 15 + 89 * X ^ 16 + 104 * X ^ 17 + 62 * X ^ 18 + 236 * X ^ 19 + 111 * X ^ 20
  have h3 : (AdjoinRoot.mk f r6) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r6 (227 + 23 * X + 85 * X ^ 2 + 223 * X ^ 3 + 99 * X ^ 5 + 237 * X ^ 6 + 63 * X ^ 7 + 191 * X ^ 8 + 187 * X ^ 9 + 178 * X ^ 10 + 156 * X ^ 11 + 223 * X ^ 12 + 208 * X ^ 13 + 131 * X ^ 14 + 21 * X ^ 15 + 98 * X ^ 16 + 106 * X ^ 17 + 80 * X ^ 18 + 148 * X ^ 19) t3 (by
      dsimp only [f, t2, r6, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 163 + 142 * X + 56 * X ^ 2 + 67 * X ^ 3 + 63 * X ^ 4 + 39 * X ^ 5 + 98 * X ^ 6 + 133 * X ^ 7 + 124 * X ^ 8 + 190 * X ^ 9 + 2 * X ^ 10 + 117 * X ^ 11 + 25 * X ^ 12 + 181 * X ^ 13 + 95 * X ^ 14 + 175 * X ^ 15 + 111 * X ^ 16 + 231 * X ^ 17 + 220 * X ^ 18 + 210 * X ^ 19 + 113 * X ^ 20
  have h6 : (AdjoinRoot.mk f r6) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (213 + 22 * X + 45 * X ^ 2 + 221 * X ^ 3 + 128 * X ^ 4 + 22 * X ^ 5 + 76 * X ^ 6 + 35 * X ^ 7 + 27 * X ^ 8 + 102 * X ^ 9 + 144 * X ^ 10 + 145 * X ^ 11 + X ^ 12 + 163 * X ^ 13 + 75 * X ^ 14 + 194 * X ^ 15 + 40 * X ^ 16 + 217 * X ^ 17 + 20 * X ^ 18 + 132 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 69 + 236 * X + 177 * X ^ 2 + 180 * X ^ 3 + 57 * X ^ 4 + 138 * X ^ 5 + 226 * X ^ 6 + 37 * X ^ 7 + 60 * X ^ 8 + 210 * X ^ 9 + 86 * X ^ 10 + 151 * X ^ 11 + 129 * X ^ 12 + 34 * X ^ 13 + 7 * X ^ 14 + 227 * X ^ 15 + 166 * X ^ 16 + 163 * X ^ 17 + 168 * X ^ 18 + 182 * X ^ 19 + 33 * X ^ 20
  have h7 : (AdjoinRoot.mk f r6) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r6 (156 + 184 * X + 156 * X ^ 2 + 9 * X ^ 3 + 160 * X ^ 4 + 90 * X ^ 5 + 66 * X ^ 6 + 47 * X ^ 7 + 113 * X ^ 8 + 173 * X ^ 9 + 94 * X ^ 10 + 75 * X ^ 11 + 110 * X ^ 12 + 230 * X ^ 13 + 42 * X ^ 14 + 42 * X ^ 15 + 13 * X ^ 16 + 33 * X ^ 17 + 155 * X ^ 18 + 96 * X ^ 19) t7 (by
      dsimp only [f, t6, r6, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 163 + 126 * X + 99 * X ^ 2 + X ^ 3 + 56 * X ^ 4 + 228 * X ^ 5 + 174 * X ^ 6 + 138 * X ^ 7 + 220 * X ^ 8 + 82 * X ^ 9 + 97 * X ^ 10 + 25 * X ^ 11 + 233 * X ^ 12 + 226 * X ^ 13 + 180 * X ^ 14 + 193 * X ^ 15 + 187 * X ^ 16 + 42 * X ^ 17 + 135 * X ^ 18 + 115 * X ^ 19 + 126 * X ^ 20
  have h14 : (AdjoinRoot.mk f r6) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (78 + 52 * X + 33 * X ^ 2 + 232 * X ^ 3 + 209 * X ^ 4 + 144 * X ^ 5 + 185 * X ^ 6 + 125 * X ^ 7 + 15 * X ^ 8 + 152 * X ^ 9 + 24 * X ^ 10 + 113 * X ^ 11 + 58 * X ^ 12 + 64 * X ^ 13 + 8 * X ^ 14 + 203 * X ^ 15 + 22 * X ^ 16 + 113 * X ^ 17 + 105 * X ^ 18 + 133 * X ^ 19) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 21 + 147 * X + 45 * X ^ 2 + 218 * X ^ 3 + 124 * X ^ 4 + 83 * X ^ 5 + 22 * X ^ 6 + 61 * X ^ 7 + 108 * X ^ 8 + 23 * X ^ 9 + 54 * X ^ 10 + 61 * X ^ 11 + 207 * X ^ 12 + 60 * X ^ 13 + 196 * X ^ 14 + 180 * X ^ 15 + 152 * X ^ 16 + 24 * X ^ 17 + 7 * X ^ 18 + 161 * X ^ 19 + 211 * X ^ 20
  have h28 : (AdjoinRoot.mk f r6) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (26 + 199 * X + 73 * X ^ 2 + 74 * X ^ 3 + 168 * X ^ 4 + 113 * X ^ 5 + 38 * X ^ 6 + 174 * X ^ 7 + 105 * X ^ 8 + 154 * X ^ 9 + 158 * X ^ 10 + 159 * X ^ 11 + 215 * X ^ 12 + 111 * X ^ 13 + 155 * X ^ 14 + 4 * X ^ 15 + 196 * X ^ 16 + 19 * X ^ 17 + 200 * X ^ 18 + 102 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 192 + 79 * X + 126 * X ^ 2 + 116 * X ^ 3 + 24 * X ^ 4 + 201 * X ^ 5 + 169 * X ^ 6 + 147 * X ^ 7 + 136 * X ^ 8 + 18 * X ^ 9 + 134 * X ^ 10 + 102 * X ^ 11 + 161 * X ^ 12 + 80 * X ^ 13 + 52 * X ^ 14 + 201 * X ^ 15 + 58 * X ^ 16 + 127 * X ^ 17 + 210 * X ^ 18 + 235 * X ^ 19 + 146 * X ^ 20
  have h29 : (AdjoinRoot.mk f r6) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r6 (108 + 164 * X + 203 * X ^ 2 + 151 * X ^ 3 + 50 * X ^ 4 + 224 * X ^ 5 + 222 * X ^ 6 + 8 * X ^ 7 + 10 * X ^ 8 + 110 * X ^ 9 + 217 * X ^ 10 + 148 * X ^ 11 + 229 * X ^ 12 + 63 * X ^ 13 + 137 * X ^ 14 + 190 * X ^ 15 + 183 * X ^ 16 + 141 * X ^ 17 + 27 * X ^ 18 + 101 * X ^ 19) t29 (by
      dsimp only [f, t28, r6, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 219 + 134 * X + 35 * X ^ 2 + 222 * X ^ 3 + 144 * X ^ 4 + 109 * X ^ 5 + 76 * X ^ 6 + 195 * X ^ 7 + 216 * X ^ 8 + 198 * X ^ 9 + 93 * X ^ 10 + 113 * X ^ 11 + 46 * X ^ 12 + 120 * X ^ 13 + 20 * X ^ 14 + 232 * X ^ 15 + 174 * X ^ 16 + 83 * X ^ 17 + 204 * X ^ 18 + 117 * X ^ 19 + 69 * X ^ 20
  have h58 : (AdjoinRoot.mk f r6) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (69 + 166 * X + 101 * X ^ 2 + 51 * X ^ 3 + 143 * X ^ 4 + 165 * X ^ 5 + 168 * X ^ 6 + 190 * X ^ 7 + 19 * X ^ 8 + 171 * X ^ 9 + 27 * X ^ 10 + 106 * X ^ 11 + 82 * X ^ 12 + 125 * X ^ 13 + 142 * X ^ 14 + 148 * X ^ 15 + 21 * X ^ 16 + 229 * X ^ 17 + 11 * X ^ 18 + 45 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 13 + 146 * X + 94 * X ^ 2 + 155 * X ^ 3 + 55 * X ^ 4 + 42 * X ^ 5 + 218 * X ^ 6 + 21 * X ^ 7 + 211 * X ^ 8 + 39 * X ^ 9 + 145 * X ^ 10 + 111 * X ^ 11 + 31 * X ^ 12 + 121 * X ^ 13 + 11 * X ^ 14 + 95 * X ^ 15 + 233 * X ^ 16 + 10 * X ^ 17 + 149 * X ^ 18 + 19 * X ^ 19 + 103 * X ^ 20
  have h59 : (AdjoinRoot.mk f r6) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r6 (64 + 27 * X + 28 * X ^ 2 + 43 * X ^ 3 + 128 * X ^ 4 + 170 * X ^ 5 + 41 * X ^ 6 + 157 * X ^ 7 + 160 * X ^ 8 + 99 * X ^ 9 + 7 * X ^ 10 + 181 * X ^ 11 + 235 * X ^ 12 + 51 * X ^ 13 + 223 * X ^ 14 + 179 * X ^ 15 + 148 * X ^ 16 + 150 * X ^ 17 + 131 * X ^ 18 + 84 * X ^ 19) t59 (by
      dsimp only [f, t58, r6, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 86 + 198 * X + 215 * X ^ 2 + 117 * X ^ 3 + 49 * X ^ 4 + 181 * X ^ 5 + 42 * X ^ 6 + 25 * X ^ 7 + 97 * X ^ 8 + 29 * X ^ 9 + 150 * X ^ 10 + 238 * X ^ 11 + 172 * X ^ 12 + 103 * X ^ 13 + 25 * X ^ 14 + 151 * X ^ 15 + 72 * X ^ 16 + 2 * X ^ 17 + 66 * X ^ 18 + 201 * X ^ 19 + 89 * X ^ 20
  have h118 : (AdjoinRoot.mk f r6) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (101 + 65 * X + 105 * X ^ 2 + 175 * X ^ 3 + 217 * X ^ 4 + 74 * X ^ 5 + 75 * X ^ 6 + 227 * X ^ 7 + 75 * X ^ 8 + 215 * X ^ 9 + 174 * X ^ 10 + 154 * X ^ 11 + 105 * X ^ 12 + 163 * X ^ 13 + 38 * X ^ 14 + 103 * X ^ 15 + 57 * X ^ 16 + 30 * X ^ 17 + 41 * X ^ 18 + 93 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 41 + 238 * X + 199 * X ^ 2 + 238 * X ^ 3 + 237 * X ^ 4 + 217 * X ^ 5 + 178 * X ^ 6 + 82 * X ^ 7 + 23 * X ^ 8 + 64 * X ^ 9 + 109 * X ^ 10 + 14 * X ^ 11 + 154 * X ^ 12 + 146 * X ^ 13 + 49 * X ^ 14 + 200 * X ^ 15 + 130 * X ^ 16 + 157 * X ^ 17 + 139 * X ^ 18 + 101 * X ^ 19 + 98 * X ^ 20
  have h119 : (AdjoinRoot.mk f r6) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r6 (118 + 173 * X + 108 * X ^ 2 + 170 * X ^ 3 + 211 * X ^ 4 + 237 * X ^ 5 + 130 * X ^ 6 + 70 * X ^ 7 + 101 * X ^ 8 + 164 * X ^ 9 + 88 * X ^ 10 + 154 * X ^ 11 + 125 * X ^ 12 + 235 * X ^ 13 + 163 * X ^ 14 + 34 * X ^ 15 + 133 * X ^ 16 + 23 * X ^ 17 + 17 * X ^ 18 + 46 * X ^ 19) t119 (by
      dsimp only [f, t118, r6, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 78 + 111 * X + 34 * X ^ 2 + 27 * X ^ 3 + 97 * X ^ 4 + 143 * X ^ 5 + 203 * X ^ 6 + 220 * X ^ 7 + 84 * X ^ 8 + 227 * X ^ 9 + 202 * X ^ 10 + 22 * X ^ 11 + 122 * X ^ 12 + 122 * X ^ 13 + 198 * X ^ 14 + 214 * X ^ 15 + 45 * X ^ 16 + 127 * X ^ 17 + 218 * X ^ 18 + 212 * X ^ 19 + 149 * X ^ 20
  have h238 : (AdjoinRoot.mk f r6) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (30 + 103 * X + 143 * X ^ 2 + 217 * X ^ 3 + 23 * X ^ 4 + 148 * X ^ 5 + 77 * X ^ 6 + 236 * X ^ 7 + 218 * X ^ 8 + 198 * X ^ 9 + 4 * X ^ 10 + 197 * X ^ 11 + 45 * X ^ 12 + 157 * X ^ 13 + 173 * X ^ 14 + 50 * X ^ 15 + 229 * X ^ 16 + 34 * X ^ 17 + 108 * X ^ 18 + 44 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r6) ^ 239 = AdjoinRoot.mk f r7 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r6 (192 + 13 * X + 51 * X ^ 2 + 113 * X ^ 3 + 16 * X ^ 4 + 131 * X ^ 5 + 171 * X ^ 6 + 193 * X ^ 7 + 17 * X ^ 8 + 11 * X ^ 9 + 137 * X ^ 10 + 125 * X ^ 11 + 88 * X ^ 12 + 156 * X ^ 13 + 71 * X ^ 14 + 10 * X ^ 15 + 28 * X ^ 16 + 149 * X ^ 17 + 109 * X ^ 18 + 171 * X ^ 19) r7 (by
      dsimp only [f, t238, r6, r7]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob7 :
    AdjoinRoot.mk f (X ^ (239 ^ 7)) = AdjoinRoot.mk f r7 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (6 + 1))) = _
  rw [show (239 ^ (6 + 1) : ℕ) = 239 ^ 6 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob6, step7]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime7 : IsCoprime f (X ^ (239 ^ 7) - X) := by
  refine coprime_of_remainder (r := r7 - X) ?_ ?_
  · simp only [map_sub, frob7]
  · refine ⟨227 + 174 * X + 24 * X ^ 2 + 4 * X ^ 3 + 119 * X ^ 4 + 112 * X ^ 5 + 215 * X ^ 6 + 112 * X ^ 7 + 91 * X ^ 8 + 207 * X ^ 9 + 49 * X ^ 10 + 24 * X ^ 11 + 194 * X ^ 12 + 199 * X ^ 13 + 200 * X ^ 14 + 197 * X ^ 15 + 102 * X ^ 16 + 128 * X ^ 17 + 179 * X ^ 18, 135 + 215 * X + 178 * X ^ 2 + 226 * X ^ 3 + 155 * X ^ 4 + 165 * X ^ 5 + 43 * X ^ 6 + 187 * X ^ 7 + 120 * X ^ 8 + 149 * X ^ 9 + 79 * X ^ 10 + 81 * X ^ 11 + 185 * X ^ 12 + 199 * X ^ 13 + 139 * X ^ 14 + 39 * X ^ 15 + 134 * X ^ 16 + 170 * X ^ 17 + 98 * X ^ 18 + 191 * X ^ 19 + 78 * X ^ 20, ?_⟩
    dsimp only [f, r7]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r8 : (ZMod 239)[X] :=
  152 + 118 * X + 228 * X ^ 2 + 115 * X ^ 3 + 170 * X ^ 4 + 79 * X ^ 5 + 202 * X ^ 6 + 39 * X ^ 7 + 76 * X ^ 8 + 229 * X ^ 9 + 198 * X ^ 10 + 143 * X ^ 11 + 89 * X ^ 12 + 162 * X ^ 13 + 149 * X ^ 14 + 74 * X ^ 15 + 31 * X ^ 16 + 130 * X ^ 17 + 118 * X ^ 18 + 139 * X ^ 19 + 169 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step8 :
    (AdjoinRoot.mk f r7) ^ 239 = AdjoinRoot.mk f r8 := by
  have h1 : (AdjoinRoot.mk f r7) ^ 1 = AdjoinRoot.mk f r7 := pow_one _
  let t2 : (ZMod 239)[X] := 94 + 198 * X + 159 * X ^ 2 + 67 * X ^ 3 + 190 * X ^ 4 + 3 * X ^ 5 + 18 * X ^ 6 + 10 * X ^ 7 + 22 * X ^ 8 + 145 * X ^ 9 + 166 * X ^ 10 + 42 * X ^ 11 + 156 * X ^ 12 + 111 * X ^ 13 + 40 * X ^ 14 + 150 * X ^ 15 + 53 * X ^ 16 + 172 * X ^ 17 + 181 * X ^ 18 + 39 * X ^ 19 + 173 * X ^ 20
  have h2 : (AdjoinRoot.mk f r7) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r7 r7 (43 + 47 * X + 93 * X ^ 2 + 106 * X ^ 3 + 16 * X ^ 4 + 69 * X ^ 5 + 55 * X ^ 6 + 29 * X ^ 7 + 164 * X ^ 8 + 125 * X ^ 9 + 147 * X ^ 10 + 41 * X ^ 11 + 129 * X ^ 12 + 151 * X ^ 13 + 25 * X ^ 14 + 56 * X ^ 15 + 12 * X ^ 16 + 101 * X ^ 17) t2 (by
      dsimp only [f, r7, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 45 + 160 * X + 152 * X ^ 2 + 206 * X ^ 3 + 176 * X ^ 4 + 67 * X ^ 5 + 18 * X ^ 6 + 212 * X ^ 7 + 162 * X ^ 8 + 201 * X ^ 9 + 44 * X ^ 10 + 220 * X ^ 11 + 138 * X ^ 12 + 113 * X ^ 13 + 131 * X ^ 14 + 86 * X ^ 15 + 164 * X ^ 16 + 140 * X ^ 17 + 201 * X ^ 18 + 133 * X ^ 19 + 106 * X ^ 20
  have h3 : (AdjoinRoot.mk f r7) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r7 (41 + 212 * X + 110 * X ^ 2 + 90 * X ^ 3 + 56 * X ^ 4 + 62 * X ^ 5 + 174 * X ^ 6 + 149 * X ^ 7 + 106 * X ^ 8 + 36 * X ^ 9 + 7 * X ^ 10 + 45 * X ^ 11 + 238 * X ^ 12 + 208 * X ^ 13 + 167 * X ^ 14 + 80 * X ^ 15 + 192 * X ^ 16 + X ^ 17 + 225 * X ^ 18) t3 (by
      dsimp only [f, t2, r7, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 113 + 107 * X + 6 * X ^ 2 + 22 * X ^ 3 + 123 * X ^ 4 + 238 * X ^ 5 + 105 * X ^ 6 + 106 * X ^ 7 + 24 * X ^ 8 + 147 * X ^ 9 + 69 * X ^ 10 + 85 * X ^ 11 + 153 * X ^ 12 + 146 * X ^ 13 + 44 * X ^ 14 + 179 * X ^ 15 + 103 * X ^ 16 + 26 * X ^ 17 + 13 * X ^ 18 + 34 * X ^ 19 + 65 * X ^ 20
  have h6 : (AdjoinRoot.mk f r7) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (225 * X + 187 * X ^ 2 + 156 * X ^ 3 + 60 * X ^ 4 + 87 * X ^ 5 + 212 * X ^ 6 + 48 * X ^ 7 + 172 * X ^ 8 + 121 * X ^ 9 + 141 * X ^ 10 + 16 * X ^ 11 + 50 * X ^ 12 + 26 * X ^ 13 + 81 * X ^ 14 + 73 * X ^ 15 + 172 * X ^ 16 + 202 * X ^ 17 + 216 * X ^ 18 + 3 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 42 + 13 * X + 225 * X ^ 2 + 143 * X ^ 3 + 20 * X ^ 4 + 8 * X ^ 5 + 7 * X ^ 6 + 94 * X ^ 7 + 219 * X ^ 8 + 67 * X ^ 9 + 150 * X ^ 10 + 216 * X ^ 11 + 225 * X ^ 12 + 121 * X ^ 13 + 11 * X ^ 14 + 61 * X ^ 15 + 233 * X ^ 16 + 169 * X ^ 17 + 62 * X ^ 18 + 75 * X ^ 19 + 5 * X ^ 20
  have h7 : (AdjoinRoot.mk f r7) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r7 (55 + 223 * X + 119 * X ^ 2 + 3 * X ^ 3 + 93 * X ^ 4 + 60 * X ^ 5 + 61 * X ^ 6 + 87 * X ^ 7 + 223 * X ^ 8 + 148 * X ^ 9 + 141 * X ^ 10 + 79 * X ^ 11 + 218 * X ^ 12 + 93 * X ^ 13 + 203 * X ^ 14 + 71 * X ^ 15 + 44 * X ^ 16 + 177 * X ^ 17 + 50 * X ^ 18) t7 (by
      dsimp only [f, t6, r7, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 129 + 106 * X + 9 * X ^ 2 + 233 * X ^ 3 + 139 * X ^ 4 + 94 * X ^ 5 + 69 * X ^ 6 + 96 * X ^ 7 + 98 * X ^ 8 + 22 * X ^ 9 + 46 * X ^ 10 + 79 * X ^ 11 + 73 * X ^ 12 + 137 * X ^ 13 + 18 * X ^ 14 + 204 * X ^ 15 + 86 * X ^ 16 + 237 * X ^ 17 + 12 * X ^ 18 + 163 * X ^ 19 + 150 * X ^ 20
  have h14 : (AdjoinRoot.mk f r7) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (187 + 84 * X + 165 * X ^ 2 + 52 * X ^ 3 + 58 * X ^ 4 + 229 * X ^ 5 + 60 * X ^ 6 + 153 * X ^ 7 + 217 * X ^ 8 + 106 * X ^ 9 + 127 * X ^ 10 + 5 * X ^ 11 + 33 * X ^ 12 + 161 * X ^ 13 + 104 * X ^ 14 + 175 * X ^ 15 + 190 * X ^ 16 + 78 * X ^ 17 + 210 * X ^ 18 + 25 * X ^ 19) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 71 + 80 * X + 225 * X ^ 2 + 57 * X ^ 3 + 119 * X ^ 4 + 17 * X ^ 5 + 42 * X ^ 6 + 37 * X ^ 7 + 193 * X ^ 8 + 211 * X ^ 9 + 176 * X ^ 10 + 124 * X ^ 11 + 97 * X ^ 12 + 224 * X ^ 13 + 53 * X ^ 14 + 152 * X ^ 15 + 79 * X ^ 16 + 76 * X ^ 17 + 96 * X ^ 18 + 198 * X ^ 19 + 56 * X ^ 20
  have h28 : (AdjoinRoot.mk f r7) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (171 + 154 * X + 126 * X ^ 2 + 194 * X ^ 3 + 71 * X ^ 4 + 175 * X ^ 5 + 180 * X ^ 6 + 78 * X ^ 7 + 19 * X ^ 8 + 75 * X ^ 9 + 221 * X ^ 10 + 133 * X ^ 11 + 78 * X ^ 12 + 234 * X ^ 13 + 150 * X ^ 14 + 121 * X ^ 15 + 208 * X ^ 16 + 236 * X ^ 17 + 31 * X ^ 18 + 34 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 29 + 110 * X + 172 * X ^ 2 + 39 * X ^ 3 + 86 * X ^ 4 + 124 * X ^ 5 + 49 * X ^ 6 + 83 * X ^ 7 + 173 * X ^ 8 + 138 * X ^ 9 + 144 * X ^ 10 + 124 * X ^ 11 + 37 * X ^ 12 + 72 * X ^ 13 + 5 * X ^ 14 + 30 * X ^ 15 + 4 * X ^ 16 + 78 * X ^ 17 + 60 * X ^ 18 + 171 * X ^ 19 + 198 * X ^ 20
  have h29 : (AdjoinRoot.mk f r7) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r7 (39 + 225 * X + 145 * X ^ 2 + 202 * X ^ 3 + 34 * X ^ 4 + 72 * X ^ 5 + 149 * X ^ 6 + 221 * X ^ 7 + 117 * X ^ 8 + 136 * X ^ 9 + 173 * X ^ 10 + 170 * X ^ 11 + 169 * X ^ 12 + 214 * X ^ 13 + 144 * X ^ 14 + 130 * X ^ 15 + 161 * X ^ 16 + 168 * X ^ 17 + 135 * X ^ 18) t29 (by
      dsimp only [f, t28, r7, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 120 + 89 * X + 174 * X ^ 2 + 195 * X ^ 3 + 159 * X ^ 4 + 92 * X ^ 5 + 215 * X ^ 6 + 155 * X ^ 7 + 29 * X ^ 8 + 175 * X ^ 9 + 8 * X ^ 10 + 34 * X ^ 11 + 122 * X ^ 12 + 211 * X ^ 13 + 12 * X ^ 14 + 80 * X ^ 15 + 36 * X ^ 16 + 64 * X ^ 17 + 225 * X ^ 18 + 19 * X ^ 19 + 158 * X ^ 20
  have h58 : (AdjoinRoot.mk f r7) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (169 + 79 * X + 6 * X ^ 2 + 173 * X ^ 3 + 167 * X ^ 4 + 210 * X ^ 5 + 218 * X ^ 6 + 97 * X ^ 7 + 34 * X ^ 8 + 178 * X ^ 9 + 98 * X ^ 10 + 193 * X ^ 11 + 179 * X ^ 12 + 140 * X ^ 13 + 176 * X ^ 14 + 8 * X ^ 15 + 232 * X ^ 16 + 147 * X ^ 17 + 193 * X ^ 18 + 8 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 36 + 46 * X + 49 * X ^ 2 + 144 * X ^ 3 + 189 * X ^ 4 + 147 * X ^ 5 + 160 * X ^ 6 + 102 * X ^ 7 + 13 * X ^ 8 + 90 * X ^ 9 + 177 * X ^ 10 + 58 * X ^ 11 + 128 * X ^ 12 + 36 * X ^ 13 + 116 * X ^ 14 + 209 * X ^ 15 + 74 * X ^ 16 + 208 * X ^ 17 + 146 * X ^ 18 + 82 * X ^ 19 + 20 * X ^ 20
  have h59 : (AdjoinRoot.mk f r7) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r7 (94 + 38 * X + 145 * X ^ 2 + 165 * X ^ 3 + 119 * X ^ 4 + 208 * X ^ 5 + 147 * X ^ 6 + 71 * X ^ 7 + 54 * X ^ 8 + 5 * X ^ 9 + 111 * X ^ 10 + 83 * X ^ 11 + 66 * X ^ 12 + 148 * X ^ 13 + 64 * X ^ 14 + 49 * X ^ 15 + 16 * X ^ 16 + 30 * X ^ 17 + 48 * X ^ 18) t59 (by
      dsimp only [f, t58, r7, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 135 + 33 * X + 238 * X ^ 2 + 220 * X ^ 3 + 91 * X ^ 4 + 6 * X ^ 5 + 115 * X ^ 6 + 35 * X ^ 7 + 203 * X ^ 8 + 168 * X ^ 9 + 162 * X ^ 10 + 216 * X ^ 11 + 59 * X ^ 12 + 184 * X ^ 13 + 90 * X ^ 14 + 39 * X ^ 15 + 59 * X ^ 16 + 132 * X ^ 17 + 75 * X ^ 18 + 133 * X ^ 19 + 147 * X ^ 20
  have h118 : (AdjoinRoot.mk f r7) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (117 + 101 * X + 192 * X ^ 2 + 209 * X ^ 3 + 124 * X ^ 4 + 174 * X ^ 5 + 229 * X ^ 6 + 163 * X ^ 7 + 119 * X ^ 8 + 228 * X ^ 9 + 11 * X ^ 10 + 43 * X ^ 11 + 111 * X ^ 12 + 70 * X ^ 13 + 53 * X ^ 14 + 69 * X ^ 15 + 195 * X ^ 16 + 191 * X ^ 17 + 137 * X ^ 18 + 161 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 89 + 177 * X + 141 * X ^ 2 + 89 * X ^ 3 + 123 * X ^ 4 + 206 * X ^ 5 + 128 * X ^ 6 + 204 * X ^ 7 + 102 * X ^ 8 + 189 * X ^ 9 + 66 * X ^ 10 + 88 * X ^ 11 + 97 * X ^ 12 + 105 * X ^ 13 + 115 * X ^ 14 + 31 * X ^ 15 + 172 * X ^ 16 + 216 * X ^ 17 + 91 * X ^ 18 + 121 * X ^ 19 + 92 * X ^ 20
  have h119 : (AdjoinRoot.mk f r7) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r7 (118 + 89 * X + 61 * X ^ 2 + 121 * X ^ 3 + 161 * X ^ 4 + 123 * X ^ 5 + 130 * X ^ 6 + 189 * X ^ 7 + 184 * X ^ 8 + 190 * X ^ 9 + 98 * X ^ 10 + 207 * X ^ 11 + 237 * X ^ 12 + 238 * X ^ 13 + 140 * X ^ 14 + 206 * X ^ 15 + 54 * X ^ 16 + 24 * X ^ 17 + 205 * X ^ 18) t119 (by
      dsimp only [f, t118, r7, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 115 + 134 * X + 176 * X ^ 2 + 235 * X ^ 3 + 209 * X ^ 4 + 216 * X ^ 5 + 51 * X ^ 6 + 121 * X ^ 7 + 96 * X ^ 8 + 27 * X ^ 9 + 192 * X ^ 10 + 93 * X ^ 11 + 12 * X ^ 12 + 221 * X ^ 13 + 218 * X ^ 14 + 163 * X ^ 15 + 13 * X ^ 16 + 190 * X ^ 17 + 214 * X ^ 18 + 230 * X ^ 19 + 99 * X ^ 20
  have h238 : (AdjoinRoot.mk f r7) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (103 + 95 * X + 123 * X ^ 2 + 16 * X ^ 3 + X ^ 4 + 133 * X ^ 5 + 40 * X ^ 6 + 79 * X ^ 7 + 167 * X ^ 8 + 9 * X ^ 9 + 154 * X ^ 10 + 138 * X ^ 11 + 112 * X ^ 12 + 147 * X ^ 13 + 156 * X ^ 14 + 159 * X ^ 15 + 54 * X ^ 16 + 213 * X ^ 17 + 193 * X ^ 18 + 99 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r7) ^ 239 = AdjoinRoot.mk f r8 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r7 (75 + 227 * X + 108 * X ^ 2 + 167 * X ^ 3 + 196 * X ^ 4 + 161 * X ^ 5 + 70 * X ^ 6 + 54 * X ^ 7 + 78 * X ^ 8 + 5 * X ^ 9 + 138 * X ^ 10 + 235 * X ^ 11 + 150 * X ^ 12 + 13 * X ^ 13 + 6 * X ^ 14 + 121 * X ^ 16 + 9 * X ^ 17 + 21 * X ^ 18) r8 (by
      dsimp only [f, t238, r7, r8]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob8 :
    AdjoinRoot.mk f (X ^ (239 ^ 8)) = AdjoinRoot.mk f r8 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (7 + 1))) = _
  rw [show (239 ^ (7 + 1) : ℕ) = 239 ^ 7 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob7, step8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime8 : IsCoprime f (X ^ (239 ^ 8) - X) := by
  refine coprime_of_remainder (r := r8 - X) ?_ ?_
  · simp only [map_sub, frob8]
  · refine ⟨73 + 138 * X + 50 * X ^ 2 + 106 * X ^ 3 + 74 * X ^ 4 + 210 * X ^ 5 + 237 * X ^ 6 + 20 * X ^ 7 + 152 * X ^ 8 + 107 * X ^ 9 + 57 * X ^ 10 + 120 * X ^ 11 + 90 * X ^ 12 + 234 * X ^ 13 + 100 * X ^ 14 + 154 * X ^ 15 + 67 * X ^ 16 + 86 * X ^ 17 + 103 * X ^ 18 + 133 * X ^ 19, 107 + 229 * X + 99 * X ^ 2 + 54 * X ^ 3 + 135 * X ^ 4 + 29 * X ^ 5 + 49 * X ^ 6 + 26 * X ^ 7 + 92 * X ^ 8 + 61 * X ^ 9 + 179 * X ^ 10 + 58 * X ^ 11 + 218 * X ^ 12 + 38 * X ^ 13 + 5 * X ^ 14 + 200 * X ^ 15 + 226 * X ^ 16 + 125 * X ^ 17 + 57 * X ^ 18 + 203 * X ^ 19 + 217 * X ^ 20, ?_⟩
    dsimp only [f, r8]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r9 : (ZMod 239)[X] :=
  147 + 104 * X + 112 * X ^ 2 + 114 * X ^ 3 + 138 * X ^ 4 + 154 * X ^ 5 + 203 * X ^ 6 + 235 * X ^ 7 + 114 * X ^ 8 + 94 * X ^ 9 + 94 * X ^ 10 + 154 * X ^ 11 + 146 * X ^ 12 + 171 * X ^ 13 + 168 * X ^ 14 + 124 * X ^ 15 + 134 * X ^ 16 + 154 * X ^ 17 + 5 * X ^ 18 + 6 * X ^ 19 + 111 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step9 :
    (AdjoinRoot.mk f r8) ^ 239 = AdjoinRoot.mk f r9 := by
  have h1 : (AdjoinRoot.mk f r8) ^ 1 = AdjoinRoot.mk f r8 := pow_one _
  let t2 : (ZMod 239)[X] := 72 + 76 * X + 180 * X ^ 2 + 23 * X ^ 3 + 175 * X ^ 4 + 123 * X ^ 5 + 41 * X ^ 6 + 42 * X ^ 7 + 55 * X ^ 8 + 69 * X ^ 9 + 80 * X ^ 10 + 221 * X ^ 11 + 146 * X ^ 12 + 32 * X ^ 13 + 9 * X ^ 14 + 76 * X ^ 15 + 189 * X ^ 16 + 37 * X ^ 17 + 56 * X ^ 18 + 56 * X ^ 19 + 202 * X ^ 20
  have h2 : (AdjoinRoot.mk f r8) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r8 r8 (133 + 63 * X + 173 * X ^ 2 + 180 * X ^ 3 + 56 * X ^ 4 + 192 * X ^ 5 + 95 * X ^ 6 + 37 * X ^ 7 + 87 * X ^ 8 + 47 * X ^ 9 + 87 * X ^ 10 + 152 * X ^ 11 + 73 * X ^ 12 + 182 * X ^ 13 + 98 * X ^ 14 + 142 * X ^ 15 + 115 * X ^ 16 + 83 * X ^ 17 + 175 * X ^ 18 + 120 * X ^ 19) t2 (by
      dsimp only [f, r8, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 104 + 206 * X + 181 * X ^ 2 + 150 * X ^ 3 + 200 * X ^ 4 + 150 * X ^ 5 + 49 * X ^ 6 + 68 * X ^ 7 + 238 * X ^ 8 + 68 * X ^ 9 + 182 * X ^ 10 + 21 * X ^ 11 + 47 * X ^ 12 + 54 * X ^ 13 + 202 * X ^ 14 + 232 * X ^ 15 + 148 * X ^ 16 + 167 * X ^ 17 + 174 * X ^ 18 + 171 * X ^ 19 + 30 * X ^ 20
  have h3 : (AdjoinRoot.mk f r8) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r8 (66 + 22 * X + 145 * X ^ 2 + 43 * X ^ 3 + 76 * X ^ 4 + 233 * X ^ 5 + X ^ 6 + 233 * X ^ 7 + 49 * X ^ 8 + 213 * X ^ 9 + 218 * X ^ 10 + 203 * X ^ 11 + 30 * X ^ 12 + 20 * X ^ 13 + 123 * X ^ 15 + 176 * X ^ 16 + 147 * X ^ 17 + X ^ 18 + 200 * X ^ 19) t3 (by
      dsimp only [f, t2, r8, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 217 + 228 * X + 225 * X ^ 2 + 202 * X ^ 3 + 192 * X ^ 4 + 104 * X ^ 5 + 32 * X ^ 6 + 25 * X ^ 7 + 9 * X ^ 8 + 185 * X ^ 9 + 86 * X ^ 10 + 222 * X ^ 11 + 235 * X ^ 12 + 50 * X ^ 13 + 84 * X ^ 14 + 227 * X ^ 15 + 87 * X ^ 16 + 104 * X ^ 17 + 42 * X ^ 18 + 175 * X ^ 19 + 13 * X ^ 20
  have h6 : (AdjoinRoot.mk f r8) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (101 + 3 * X + 154 * X ^ 2 + 171 * X ^ 3 + 123 * X ^ 4 + 45 * X ^ 5 + 88 * X ^ 6 + 223 * X ^ 7 + 227 * X ^ 8 + 162 * X ^ 9 + 68 * X ^ 10 + 32 * X ^ 11 + 55 * X ^ 12 + 2 * X ^ 13 + 179 * X ^ 14 + 204 * X ^ 15 + 184 * X ^ 16 + 3 * X ^ 17 + 141 * X ^ 18 + 183 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 140 + 104 * X + 100 * X ^ 2 + 213 * X ^ 3 + 237 * X ^ 4 + 34 * X ^ 5 + 117 * X ^ 6 + 226 * X ^ 7 + 18 * X ^ 8 + 94 * X ^ 9 + 41 * X ^ 10 + 191 * X ^ 11 + 122 * X ^ 12 + 118 * X ^ 13 + 64 * X ^ 14 + 145 * X ^ 15 + 180 * X ^ 16 + 121 * X ^ 17 + 201 * X ^ 18 + 134 * X ^ 19 + 139 * X ^ 20
  have h7 : (AdjoinRoot.mk f r8) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r8 (25 + 229 * X + 87 * X ^ 2 + 110 * X ^ 3 + 210 * X ^ 4 + 189 * X ^ 5 + 167 * X ^ 6 + 211 * X ^ 7 + 49 * X ^ 8 + 61 * X ^ 9 + 131 * X ^ 10 + 229 * X ^ 11 + 203 * X ^ 12 + 103 * X ^ 13 + 130 * X ^ 14 + 116 * X ^ 15 + 6 * X ^ 16 + 62 * X ^ 17 + 131 * X ^ 18 + 46 * X ^ 19) t7 (by
      dsimp only [f, t6, r8, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 198 + 232 * X + 36 * X ^ 2 + 21 * X ^ 3 + 140 * X ^ 4 + 220 * X ^ 5 + 229 * X ^ 6 + 25 * X ^ 7 + 147 * X ^ 8 + 159 * X ^ 9 + 212 * X ^ 10 + 162 * X ^ 11 + 161 * X ^ 12 + 115 * X ^ 13 + 89 * X ^ 14 + 187 * X ^ 15 + 180 * X ^ 16 + 167 * X ^ 17 + 152 * X ^ 18 + 3 * X ^ 19 + 237 * X ^ 20
  have h14 : (AdjoinRoot.mk f r8) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (84 + 193 * X + 43 * X ^ 2 + 171 * X ^ 3 + 118 * X ^ 4 + 204 * X ^ 5 + 28 * X ^ 6 + 212 * X ^ 7 + 236 * X ^ 8 + 67 * X ^ 9 + 73 * X ^ 10 + 149 * X ^ 11 + 153 * X ^ 12 + 95 * X ^ 13 + 161 * X ^ 14 + 153 * X ^ 15 + 167 * X ^ 16 + 156 * X ^ 17 + 24 * X ^ 18 + 201 * X ^ 19) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 214 + 205 * X + 174 * X ^ 2 + 117 * X ^ 3 + 81 * X ^ 4 + 29 * X ^ 5 + 32 * X ^ 6 + 226 * X ^ 7 + 45 * X ^ 8 + X ^ 9 + 197 * X ^ 10 + 83 * X ^ 11 + 214 * X ^ 12 + 134 * X ^ 13 + 31 * X ^ 14 + 232 * X ^ 15 + 29 * X ^ 16 + 3 * X ^ 17 + 190 * X ^ 18 + 94 * X ^ 19 + 137 * X ^ 20
  have h28 : (AdjoinRoot.mk f r8) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (20 + 83 * X + 28 * X ^ 2 + 218 * X ^ 3 + 133 * X ^ 4 + 149 * X ^ 5 + 234 * X ^ 6 + 137 * X ^ 7 + 50 * X ^ 8 + 166 * X ^ 9 + 12 * X ^ 10 + 149 * X ^ 11 + 149 * X ^ 12 + 20 * X ^ 13 + 102 * X ^ 14 + 140 * X ^ 15 + 158 * X ^ 16 + 233 * X ^ 17 + 45 * X ^ 18 + 4 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 73 + 155 * X + 98 * X ^ 2 + 136 * X ^ 3 + 226 * X ^ 4 + 134 * X ^ 5 + 126 * X ^ 6 + 65 * X ^ 7 + 213 * X ^ 8 + 217 * X ^ 9 + 19 * X ^ 10 + 237 * X ^ 11 + 82 * X ^ 12 + 88 * X ^ 13 + 14 * X ^ 14 + 193 * X ^ 15 + 45 * X ^ 16 + 111 * X ^ 17 + 5 * X ^ 18 + 160 * X ^ 19 + 166 * X ^ 20
  have h29 : (AdjoinRoot.mk f r8) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r8 (21 + 125 * X + 144 * X ^ 2 + 157 * X ^ 3 + 202 * X ^ 4 + 21 * X ^ 5 + 166 * X ^ 6 + 95 * X ^ 7 + 66 * X ^ 8 + 193 * X ^ 9 + 227 * X ^ 10 + 66 * X ^ 11 + 220 * X ^ 12 + 139 * X ^ 13 + 56 * X ^ 14 + 94 * X ^ 15 + 56 * X ^ 16 + 125 * X ^ 17 + 205 * X ^ 18 + 209 * X ^ 19) t29 (by
      dsimp only [f, t28, r8, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 75 + 156 * X + 50 * X ^ 2 + 231 * X ^ 3 + 65 * X ^ 4 + 22 * X ^ 5 + 78 * X ^ 6 + 126 * X ^ 7 + 19 * X ^ 8 + 162 * X ^ 9 + 147 * X ^ 10 + 126 * X ^ 11 + 153 * X ^ 12 + 230 * X ^ 13 + 17 * X ^ 14 + 215 * X ^ 15 + 232 * X ^ 16 + 35 * X ^ 17 + 105 * X ^ 18 + 156 * X ^ 19 + 10 * X ^ 20
  have h58 : (AdjoinRoot.mk f r8) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (70 + 226 * X + 139 * X ^ 2 + 87 * X ^ 4 + 192 * X ^ 5 + 186 * X ^ 6 + 83 * X ^ 7 + 2 * X ^ 8 + 147 * X ^ 9 + 210 * X ^ 10 + 187 * X ^ 11 + 139 * X ^ 12 + 116 * X ^ 13 + 36 * X ^ 14 + 14 * X ^ 15 + 143 * X ^ 16 + 238 * X ^ 17 + 58 * X ^ 18 + 71 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 168 + 9 * X + 224 * X ^ 2 + 44 * X ^ 3 + 142 * X ^ 4 + 3 * X ^ 5 + 65 * X ^ 6 + X ^ 7 + 6 * X ^ 8 + 13 * X ^ 9 + 132 * X ^ 10 + 69 * X ^ 11 + 96 * X ^ 12 + 188 * X ^ 13 + 49 * X ^ 14 + 152 * X ^ 15 + 210 * X ^ 16 + 75 * X ^ 17 + 232 * X ^ 18 + 127 * X ^ 19 + 8 * X ^ 20
  have h59 : (AdjoinRoot.mk f r8) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r8 (137 + 190 * X + 65 * X ^ 2 + 231 * X ^ 3 + 105 * X ^ 4 + 89 * X ^ 5 + 116 * X ^ 6 + 54 * X ^ 7 + 15 * X ^ 8 + 154 * X ^ 9 + 175 * X ^ 10 + 47 * X ^ 11 + 169 * X ^ 12 + 115 * X ^ 13 + 70 * X ^ 14 + 92 * X ^ 15 + 48 * X ^ 16 + 188 * X ^ 17 + 93 * X ^ 18 + 17 * X ^ 19) t59 (by
      dsimp only [f, t58, r8, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 92 + 192 * X + 97 * X ^ 2 + 48 * X ^ 3 + 188 * X ^ 4 + 16 * X ^ 5 + 163 * X ^ 6 + 134 * X ^ 7 + 128 * X ^ 8 + 84 * X ^ 9 + 113 * X ^ 10 + 229 * X ^ 11 + 117 * X ^ 12 + 177 * X ^ 13 + 168 * X ^ 14 + 81 * X ^ 15 + 19 * X ^ 16 + 109 * X ^ 17 + 174 * X ^ 18 + 149 * X ^ 19 + 85 * X ^ 20
  have h118 : (AdjoinRoot.mk f r8) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (30 + 104 * X + 28 * X ^ 2 + 206 * X ^ 3 + 145 * X ^ 4 + 50 * X ^ 5 + 85 * X ^ 6 + 62 * X ^ 7 + 43 * X ^ 8 + 190 * X ^ 9 + 29 * X ^ 10 + 197 * X ^ 11 + 90 * X ^ 12 + 42 * X ^ 13 + 185 * X ^ 14 + 137 * X ^ 15 + 199 * X ^ 16 + 76 * X ^ 17 + 76 * X ^ 18 + 64 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 21 + 209 * X + 161 * X ^ 2 + 209 * X ^ 3 + 156 * X ^ 4 + 101 * X ^ 5 + 152 * X ^ 6 + 227 * X ^ 7 + 166 * X ^ 8 + 15 * X ^ 9 + 21 * X ^ 10 + 59 * X ^ 11 + 31 * X ^ 12 + 30 * X ^ 13 + 236 * X ^ 14 + 216 * X ^ 15 + 179 * X ^ 16 + 56 * X ^ 17 + 145 * X ^ 18 + 48 * X ^ 19 + 236 * X ^ 20
  have h119 : (AdjoinRoot.mk f r8) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r8 (25 + 200 * X + 94 * X ^ 2 + 223 * X ^ 3 + 94 * X ^ 4 + 150 * X ^ 5 + 172 * X ^ 6 + 80 * X ^ 7 + 204 * X ^ 8 + 169 * X ^ 9 + 98 * X ^ 10 + 66 * X ^ 11 + 122 * X ^ 12 + 110 * X ^ 13 + 5 * X ^ 14 + 95 * X ^ 15 + 161 * X ^ 16 + 112 * X ^ 17 + 128 * X ^ 18 + 25 * X ^ 19) t119 (by
      dsimp only [f, t118, r8, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 125 + 207 * X + 84 * X ^ 2 + 150 * X ^ 3 + 125 * X ^ 4 + 59 * X ^ 5 + 167 * X ^ 6 + 109 * X ^ 7 + 198 * X ^ 8 + 191 * X ^ 9 + 109 * X ^ 10 + 120 * X ^ 11 + 172 * X ^ 12 + 45 * X ^ 13 + 116 * X ^ 14 + 10 * X ^ 15 + 137 * X ^ 16 + 218 * X ^ 17 + 54 * X ^ 18 + 185 * X ^ 19 + 215 * X ^ 20
  have h238 : (AdjoinRoot.mk f r8) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (206 + 224 * X + 29 * X ^ 2 + 147 * X ^ 3 + 30 * X ^ 4 + 24 * X ^ 5 + 225 * X ^ 6 + 146 * X ^ 7 + 101 * X ^ 8 + 123 * X ^ 9 + 208 * X ^ 10 + 117 * X ^ 11 + 46 * X ^ 12 + 205 * X ^ 13 + 32 * X ^ 14 + 17 * X ^ 15 + 177 * X ^ 16 + 5 * X ^ 17 + 139 * X ^ 18 + 9 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r8) ^ 239 = AdjoinRoot.mk f r9 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r8 (12 + 111 * X + 7 * X ^ 2 + 188 * X ^ 3 + 101 * X ^ 4 + 52 * X ^ 5 + 186 * X ^ 6 + 81 * X ^ 7 + 178 * X ^ 8 + 130 * X ^ 9 + 133 * X ^ 10 + 138 * X ^ 11 + 11 * X ^ 12 + 196 * X ^ 13 + 2 * X ^ 14 + 67 * X ^ 15 + 29 * X ^ 16 + 238 * X ^ 17 + 6 * X ^ 18 + 7 * X ^ 19) r9 (by
      dsimp only [f, t238, r8, r9]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob9 :
    AdjoinRoot.mk f (X ^ (239 ^ 9)) = AdjoinRoot.mk f r9 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (8 + 1))) = _
  rw [show (239 ^ (8 + 1) : ℕ) = 239 ^ 8 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob8, step9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime9 : IsCoprime f (X ^ (239 ^ 9) - X) := by
  refine coprime_of_remainder (r := r9 - X) ?_ ?_
  · simp only [map_sub, frob9]
  · refine ⟨30 + 224 * X + 43 * X ^ 2 + 111 * X ^ 3 + 189 * X ^ 4 + 46 * X ^ 5 + 120 * X ^ 6 + 67 * X ^ 7 + 144 * X ^ 8 + 68 * X ^ 9 + 98 * X ^ 10 + 25 * X ^ 11 + 6 * X ^ 12 + 22 * X ^ 13 + 184 * X ^ 14 + 59 * X ^ 15 + X ^ 16 + 172 * X ^ 17 + 218 * X ^ 18 + 63 * X ^ 19, 33 + 166 * X + 184 * X ^ 2 + 34 * X ^ 3 + 32 * X ^ 4 + 78 * X ^ 5 + 9 * X ^ 6 + 157 * X ^ 7 + 235 * X ^ 8 + 94 * X ^ 9 + 187 * X ^ 10 + 41 * X ^ 11 + 91 * X ^ 12 + 152 * X ^ 13 + 194 * X ^ 14 + 186 * X ^ 15 + 72 * X ^ 16 + 138 * X ^ 17 + 142 * X ^ 18 + 144 * X ^ 19 + 148 * X ^ 20, ?_⟩
    dsimp only [f, r9]
    ring_nf <;> reduce_mod_char <;> ring

private noncomputable def r10 : (ZMod 239)[X] :=
  96 + 162 * X + 192 * X ^ 2 + 145 * X ^ 3 + 5 * X ^ 4 + 177 * X ^ 5 + 66 * X ^ 6 + 51 * X ^ 7 + 216 * X ^ 8 + 157 * X ^ 9 + 167 * X ^ 10 + 44 * X ^ 11 + 53 * X ^ 12 + 146 * X ^ 13 + 102 * X ^ 14 + 50 * X ^ 15 + 70 * X ^ 16 + 123 * X ^ 17 + 117 * X ^ 18 + 145 * X ^ 19 + 217 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem step10 :
    (AdjoinRoot.mk f r9) ^ 239 = AdjoinRoot.mk f r10 := by
  have h1 : (AdjoinRoot.mk f r9) ^ 1 = AdjoinRoot.mk f r9 := pow_one _
  let t2 : (ZMod 239)[X] := 175 + 160 * X + 193 * X ^ 2 + 154 * X ^ 3 + 104 * X ^ 4 + 233 * X ^ 5 + 162 * X ^ 6 + 222 * X ^ 7 + 184 * X ^ 8 + 25 * X ^ 9 + 148 * X ^ 10 + 134 * X ^ 11 + 135 * X ^ 12 + 52 * X ^ 13 + 19 * X ^ 14 + 27 * X ^ 15 + 115 * X ^ 16 + 187 * X ^ 17 + 112 * X ^ 18 + 205 * X ^ 19 + 56 * X ^ 20
  have h2 : (AdjoinRoot.mk f r9) ^ 2 = AdjoinRoot.mk f t2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, h1]
    exact mul_residue f r9 r9 (135 + 235 * X + 135 * X ^ 2 + 9 * X ^ 3 + 9 * X ^ 4 + 158 * X ^ 5 + 236 * X ^ 6 + 144 * X ^ 7 + 47 * X ^ 8 + 113 * X ^ 9 + 203 * X ^ 10 + 166 * X ^ 11 + 62 * X ^ 12 + 132 * X ^ 13 + 68 * X ^ 14 + 108 * X ^ 15 + 127 * X ^ 16 + 168 * X ^ 17 + 106 * X ^ 18 + 132 * X ^ 19) t2 (by
      dsimp only [f, r9, t2]
      ring_nf <;> reduce_mod_char <;> ring)
  let t3 : (ZMod 239)[X] := 129 + 20 * X + 144 * X ^ 2 + 14 * X ^ 3 + 115 * X ^ 4 + 162 * X ^ 5 + 38 * X ^ 6 + 151 * X ^ 7 + 147 * X ^ 8 + 74 * X ^ 9 + 87 * X ^ 10 + 233 * X ^ 11 + 85 * X ^ 12 + 196 * X ^ 13 + 235 * X ^ 14 + 145 * X ^ 15 + 147 * X ^ 16 + 192 * X ^ 17 + 137 * X ^ 18 + 7 * X ^ 19 + 226 * X ^ 20
  have h3 : (AdjoinRoot.mk f r9) ^ 3 = AdjoinRoot.mk f t3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, h1]
    exact mul_residue f t2 r9 (195 + 83 * X + 68 * X ^ 2 + 48 * X ^ 3 + 200 * X ^ 4 + 234 * X ^ 5 + 111 * X ^ 6 + 193 * X ^ 7 + 15 * X ^ 8 + 208 * X ^ 9 + 128 * X ^ 10 + 116 * X ^ 11 + 185 * X ^ 12 + 135 * X ^ 13 + 217 * X ^ 14 + 205 * X ^ 15 + 150 * X ^ 16 + 107 * X ^ 17 + 56 * X ^ 18 + 2 * X ^ 19) t3 (by
      dsimp only [f, t2, r9, t3]
      ring_nf <;> reduce_mod_char <;> ring)
  let t6 : (ZMod 239)[X] := 176 + 86 * X + 29 * X ^ 2 + 91 * X ^ 3 + 147 * X ^ 4 + 94 * X ^ 5 + 186 * X ^ 6 + 217 * X ^ 7 + 220 * X ^ 8 + 33 * X ^ 9 + 183 * X ^ 10 + 127 * X ^ 11 + 163 * X ^ 12 + 103 * X ^ 13 + 21 * X ^ 14 + 17 * X ^ 15 + 9 * X ^ 16 + 32 * X ^ 17 + 150 * X ^ 18 + 67 * X ^ 19 + 165 * X ^ 20
  have h6 : (AdjoinRoot.mk f r9) ^ 6 = AdjoinRoot.mk f t6 := by
    rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, h3]
    exact mul_residue f t3 t3 (216 + 102 * X + 83 * X ^ 2 + 159 * X ^ 3 + 227 * X ^ 4 + 6 * X ^ 5 + 207 * X ^ 6 + 214 * X ^ 7 + 157 * X ^ 8 + 227 * X ^ 9 + 221 * X ^ 10 + 111 * X ^ 11 + 108 * X ^ 12 + 31 * X ^ 13 + 120 * X ^ 14 + 228 * X ^ 15 + 198 * X ^ 16 + 2 * X ^ 17 + 135 * X ^ 18 + 169 * X ^ 19) t6 (by
      dsimp only [f, t3, t6]
      ring_nf <;> reduce_mod_char <;> ring)
  let t7 : (ZMod 239)[X] := 115 + 225 * X + 3 * X ^ 2 + 38 * X ^ 3 + 48 * X ^ 4 + 3 * X ^ 5 + 85 * X ^ 6 + 63 * X ^ 7 + 96 * X ^ 8 + 191 * X ^ 9 + 200 * X ^ 10 + 186 * X ^ 11 + 12 * X ^ 12 + 42 * X ^ 13 + 2 * X ^ 14 + 182 * X ^ 15 + 175 * X ^ 16 + 139 * X ^ 17 + 182 * X ^ 18 + 136 * X ^ 19
  have h7 : (AdjoinRoot.mk f r9) ^ 7 = AdjoinRoot.mk f t7 := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, h6, h1]
    exact mul_residue f t6 r9 (126 + 146 * X + 113 * X ^ 2 + 189 * X ^ 3 + 216 * X ^ 4 + 198 * X ^ 5 + 174 * X ^ 6 + 197 * X ^ 7 + 147 * X ^ 8 + 38 * X ^ 9 + 58 * X ^ 10 + 21 * X ^ 11 + 100 * X ^ 12 + 237 * X ^ 13 + 208 * X ^ 14 + 132 * X ^ 15 + 180 * X ^ 16 + 160 * X ^ 17 + 3 * X ^ 18 + 151 * X ^ 19) t7 (by
      dsimp only [f, t6, r9, t7]
      ring_nf <;> reduce_mod_char <;> ring)
  let t14 : (ZMod 239)[X] := 212 + 219 * X + 110 * X ^ 2 + 189 * X ^ 3 + 183 * X ^ 4 + 72 * X ^ 5 + 84 * X ^ 6 + 58 * X ^ 7 + 181 * X ^ 8 + 45 * X ^ 9 + 234 * X ^ 10 + 127 * X ^ 11 + 164 * X ^ 12 + 85 * X ^ 13 + 82 * X ^ 14 + 60 * X ^ 15 + 139 * X ^ 16 + 91 * X ^ 17 + 173 * X ^ 18 + 99 * X ^ 19 + 75 * X ^ 20
  have h14 : (AdjoinRoot.mk f r9) ^ 14 = AdjoinRoot.mk f t14 := by
    rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, h7]
    exact mul_residue f t7 t7 (159 + 202 * X + 227 * X ^ 2 + 77 * X ^ 3 + 100 * X ^ 4 + 149 * X ^ 5 + 151 * X ^ 6 + 231 * X ^ 7 + 209 * X ^ 8 + 89 * X ^ 9 + 68 * X ^ 10 + 187 * X ^ 11 + 152 * X ^ 12 + 233 * X ^ 13 + 118 * X ^ 14 + 169 * X ^ 15 + 221 * X ^ 16 + 93 * X ^ 17) t14 (by
      dsimp only [f, t7, t14]
      ring_nf <;> reduce_mod_char <;> ring)
  let t28 : (ZMod 239)[X] := 132 + 95 * X + 67 * X ^ 2 + 211 * X ^ 3 + 137 * X ^ 4 + 106 * X ^ 5 + 79 * X ^ 6 + 153 * X ^ 7 + 178 * X ^ 8 + 129 * X ^ 9 + 6 * X ^ 10 + 151 * X ^ 11 + 54 * X ^ 12 + 175 * X ^ 13 + 77 * X ^ 14 + 154 * X ^ 15 + 141 * X ^ 16 + 62 * X ^ 17 + 106 * X ^ 18 + 50 * X ^ 19 + 187 * X ^ 20
  have h28 : (AdjoinRoot.mk f r9) ^ 28 = AdjoinRoot.mk f t28 := by
    rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, h14]
    exact mul_residue f t14 t14 (188 + 76 * X + 57 * X ^ 2 + 234 * X ^ 3 + 102 * X ^ 4 + 133 * X ^ 5 + 4 * X ^ 6 + 17 * X ^ 7 + 7 * X ^ 8 + 207 * X ^ 9 + 174 * X ^ 10 + 23 * X ^ 11 + 121 * X ^ 12 + 183 * X ^ 13 + 15 * X ^ 14 + 133 * X ^ 15 + 139 * X ^ 16 + 188 * X ^ 17 + 183 * X ^ 18 + 128 * X ^ 19) t28 (by
      dsimp only [f, t14, t28]
      ring_nf <;> reduce_mod_char <;> ring)
  let t29 : (ZMod 239)[X] := 166 + 192 * X + 76 * X ^ 2 + 233 * X ^ 3 + 191 * X ^ 4 + 7 * X ^ 5 + 228 * X ^ 6 + 160 * X ^ 7 + 23 * X ^ 8 + 161 * X ^ 9 + 193 * X ^ 10 + 46 * X ^ 11 + 42 * X ^ 12 + 221 * X ^ 13 + 58 * X ^ 14 + 230 * X ^ 15 + 177 * X ^ 16 + 23 * X ^ 17 + 7 * X ^ 18 + 16 * X ^ 19 + 178 * X ^ 20
  have h29 : (AdjoinRoot.mk f r9) ^ 29 = AdjoinRoot.mk f t29 := by
    rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, h28, h1]
    exact mul_residue f t28 r9 (86 + 156 * X + 47 * X ^ 2 + 69 * X ^ 3 + 56 * X ^ 4 + 33 * X ^ 5 + 205 * X ^ 6 + 31 * X ^ 7 + 15 * X ^ 8 + 129 * X ^ 9 + 226 * X ^ 10 + 22 * X ^ 11 + 51 * X ^ 12 + 207 * X ^ 13 + 40 * X ^ 14 + 173 * X ^ 15 + 42 * X ^ 16 + 104 * X ^ 17 + 184 * X ^ 18 + 203 * X ^ 19) t29 (by
      dsimp only [f, t28, r9, t29]
      ring_nf <;> reduce_mod_char <;> ring)
  let t58 : (ZMod 239)[X] := 203 + 172 * X + 40 * X ^ 2 + 78 * X ^ 3 + 185 * X ^ 4 + 155 * X ^ 5 + 183 * X ^ 6 + 99 * X ^ 7 + 169 * X ^ 8 + 169 * X ^ 9 + 175 * X ^ 10 + 57 * X ^ 11 + 59 * X ^ 12 + 179 * X ^ 13 + 171 * X ^ 14 + 147 * X ^ 16 + 33 * X ^ 17 + 195 * X ^ 18 + 154 * X ^ 19 + 202 * X ^ 20
  have h58 : (AdjoinRoot.mk f r9) ^ 58 = AdjoinRoot.mk f t58 := by
    rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, h29]
    exact mul_residue f t29 t29 (159 + 163 * X + 139 * X ^ 2 + 129 * X ^ 3 + 228 * X ^ 4 + 59 * X ^ 5 + 178 * X ^ 6 + 148 * X ^ 7 + 102 * X ^ 8 + 6 * X ^ 9 + 132 * X ^ 10 + 116 * X ^ 11 + 3 * X ^ 12 + 204 * X ^ 13 + 59 * X ^ 14 + 154 * X ^ 15 + 165 * X ^ 16 + 191 * X ^ 17 + 225 * X ^ 18 + 136 * X ^ 19) t58 (by
      dsimp only [f, t29, t58]
      ring_nf <;> reduce_mod_char <;> ring)
  let t59 : (ZMod 239)[X] := 57 + 108 * X + 210 * X ^ 2 + 150 * X ^ 3 + 186 * X ^ 4 + 32 * X ^ 5 + 49 * X ^ 6 + 8 * X ^ 7 + 124 * X ^ 8 + 58 * X ^ 9 + 82 * X ^ 10 + 32 * X ^ 11 + 175 * X ^ 12 + 9 * X ^ 13 + 74 * X ^ 14 + 231 * X ^ 15 + 230 * X ^ 16 + 117 * X ^ 17 + 197 * X ^ 18 + 180 * X ^ 19 + 87 * X ^ 20
  have h59 : (AdjoinRoot.mk f r9) ^ 59 = AdjoinRoot.mk f t59 := by
    rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, h58, h1]
    exact mul_residue f t58 r9 (39 + 12 * X + 71 * X ^ 2 + 114 * X ^ 3 + 223 * X ^ 4 + 184 * X ^ 5 + 62 * X ^ 6 + 21 * X ^ 7 + 224 * X ^ 8 + 97 * X ^ 9 + 133 * X ^ 10 + 31 * X ^ 11 + 201 * X ^ 12 + 231 * X ^ 13 + 141 * X ^ 14 + 167 * X ^ 15 + 13 * X ^ 16 + 110 * X ^ 17 + 232 * X ^ 18 + 195 * X ^ 19) t59 (by
      dsimp only [f, t58, r9, t59]
      ring_nf <;> reduce_mod_char <;> ring)
  let t118 : (ZMod 239)[X] := 123 + 231 * X + 93 * X ^ 2 + 92 * X ^ 3 + 147 * X ^ 4 + 223 * X ^ 5 + 54 * X ^ 7 + 206 * X ^ 8 + 184 * X ^ 9 + 72 * X ^ 10 + 119 * X ^ 11 + 156 * X ^ 12 + 145 * X ^ 13 + 25 * X ^ 14 + 104 * X ^ 15 + 69 * X ^ 16 + 87 * X ^ 17 + 93 * X ^ 18 + 169 * X ^ 19 + 221 * X ^ 20
  have h118 : (AdjoinRoot.mk f r9) ^ 118 = AdjoinRoot.mk f t118 := by
    rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, h59]
    exact mul_residue f t59 t59 (26 + 32 * X + 186 * X ^ 2 + 27 * X ^ 3 + 164 * X ^ 4 + 206 * X ^ 5 + 129 * X ^ 6 + 86 * X ^ 7 + 145 * X ^ 8 + 19 * X ^ 9 + 163 * X ^ 10 + 39 * X ^ 11 + 221 * X ^ 12 + 174 * X ^ 13 + 121 * X ^ 14 + 170 * X ^ 15 + 134 * X ^ 16 + 62 * X ^ 17 + 140 * X ^ 18 + 160 * X ^ 19) t118 (by
      dsimp only [f, t59, t118]
      ring_nf <;> reduce_mod_char <;> ring)
  let t119 : (ZMod 239)[X] := 10 + 83 * X + 29 * X ^ 2 + 48 * X ^ 3 + 134 * X ^ 4 + 82 * X ^ 5 + 189 * X ^ 6 + 98 * X ^ 7 + 198 * X ^ 8 + 106 * X ^ 9 + 118 * X ^ 10 + 206 * X ^ 11 + 234 * X ^ 12 + 202 * X ^ 13 + 17 * X ^ 14 + 146 * X ^ 15 + 83 * X ^ 16 + 109 * X ^ 17 + 126 * X ^ 18 + 72 * X ^ 19 + 91 * X ^ 20
  have h119 : (AdjoinRoot.mk f r9) ^ 119 = AdjoinRoot.mk f t119 := by
    rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, h118, h1]
    exact mul_residue f t118 r9 (74 + 33 * X + 187 * X ^ 2 + 81 * X ^ 3 + 178 * X ^ 4 + 93 * X ^ 5 + 178 * X ^ 6 + 233 * X ^ 7 + 43 * X ^ 8 + 77 * X ^ 9 + 161 * X ^ 10 + 37 * X ^ 11 + 87 * X ^ 12 + 232 * X ^ 13 + 140 * X ^ 14 + 124 * X ^ 15 + 65 * X ^ 16 + 28 * X ^ 17 + 98 * X ^ 18 + 153 * X ^ 19) t119 (by
      dsimp only [f, t118, r9, t119]
      ring_nf <;> reduce_mod_char <;> ring)
  let t238 : (ZMod 239)[X] := 34 + 231 * X + 221 * X ^ 2 + 211 * X ^ 3 + 53 * X ^ 4 + 230 * X ^ 5 + 61 * X ^ 6 + 203 * X ^ 7 + 16 * X ^ 8 + 180 * X ^ 9 + 68 * X ^ 10 + 10 * X ^ 11 + 167 * X ^ 12 + 192 * X ^ 13 + 107 * X ^ 14 + 42 * X ^ 15 + 56 * X ^ 16 + 220 * X ^ 17 + 67 * X ^ 18 + 33 * X ^ 19 + 82 * X ^ 20
  have h238 : (AdjoinRoot.mk f r9) ^ 238 = AdjoinRoot.mk f t238 := by
    rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, h119]
    exact mul_residue f t119 t119 (40 + 143 * X + 208 * X ^ 2 + 212 * X ^ 3 + 28 * X ^ 4 + 110 * X ^ 5 + 95 * X ^ 6 + 85 * X ^ 7 + 47 * X ^ 8 + 180 * X ^ 9 + 41 * X ^ 10 + 54 * X ^ 11 + 233 * X ^ 12 + 187 * X ^ 13 + 146 * X ^ 14 + 165 * X ^ 15 + 225 * X ^ 16 + 195 * X ^ 17 + 196 * X ^ 18 + 155 * X ^ 19) t238 (by
      dsimp only [f, t119, t238]
      ring_nf <;> reduce_mod_char <;> ring)
  have h239 : (AdjoinRoot.mk f r9) ^ 239 = AdjoinRoot.mk f r10 := by
    rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, h238, h1]
    exact mul_residue f t238 r9 (16 + 84 * X + 112 * X ^ 2 + 67 * X ^ 3 + 118 * X ^ 4 + 148 * X ^ 5 + 3 * X ^ 6 + 153 * X ^ 7 + 180 * X ^ 8 + 80 * X ^ 9 + 123 * X ^ 10 + 48 * X ^ 11 + 131 * X ^ 12 + 191 * X ^ 13 + 161 * X ^ 14 + 180 * X ^ 15 + 72 * X ^ 16 + 31 * X ^ 17 + 138 * X ^ 18 + 20 * X ^ 19) r10 (by
      dsimp only [f, t238, r9, r10]
      ring_nf <;> reduce_mod_char <;> ring)
  exact h239

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob10 :
    AdjoinRoot.mk f (X ^ (239 ^ 10)) = AdjoinRoot.mk f r10 := by
  change AdjoinRoot.mk f (X ^ (239 ^ (9 + 1))) = _
  rw [show (239 ^ (9 + 1) : ℕ) = 239 ^ 9 * 239 by exact pow_succ _ _,
    pow_mul, map_pow, frob9, step10]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem frob_coprime10 : IsCoprime f (X ^ (239 ^ 10) - X) := by
  refine coprime_of_remainder (r := r10 - X) ?_ ?_
  · simp only [map_sub, frob10]
  · refine ⟨146 + 189 * X + 178 * X ^ 2 + 164 * X ^ 3 + 130 * X ^ 4 + 63 * X ^ 5 + 166 * X ^ 6 + 129 * X ^ 7 + 154 * X ^ 8 + 52 * X ^ 9 + 195 * X ^ 10 + 23 * X ^ 11 + 141 * X ^ 12 + 74 * X ^ 13 + 217 * X ^ 14 + 145 * X ^ 15 + 186 * X ^ 16 + 202 * X ^ 17 + 127 * X ^ 18 + 74 * X ^ 19, 177 + 214 * X + 81 * X ^ 2 + 230 * X ^ 3 + 115 * X ^ 4 + 89 * X ^ 5 + 87 * X ^ 6 + 173 * X ^ 7 + 160 * X ^ 8 + 58 * X ^ 9 + 228 * X ^ 10 + 147 * X ^ 11 + 210 * X ^ 12 + 60 * X ^ 13 + 167 * X ^ 14 + 72 * X ^ 15 + 102 * X ^ 16 + 144 * X ^ 17 + 86 * X ^ 18 + 180 * X ^ 19 + 112 * X ^ 20, ?_⟩
    dsimp only [f, r10]
    ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cert_degree : f.natDegree = 21 := by
  unfold f
  compute_degree!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cert_monic : f.Monic := by
  unfold f
  monicity!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cert_irred : Irreducible f := by
  apply irreducible_of_frobenius_coprime (n := 21) cert_monic cert_degree (by decide)
  intro d hd hu
  have hu' : d ≤ 10 := hu
  interval_cases d
  · exact frob_coprime1
  · exact frob_coprime2
  · exact frob_coprime3
  · exact frob_coprime4
  · exact frob_coprime5
  · exact frob_coprime6
  · exact frob_coprime7
  · exact frob_coprime8
  · exact frob_coprime9
  · exact frob_coprime10

set_option maxRecDepth 8192 in
private theorem coeff_certificate : ∀ i : Fin 22,
    (sunCoefficient 21 (21 - i.val) : ZMod 239) =
      (#[ 157, 60, 178, 181, 36, 62, 220, 12, 56, 96, 130, 182, 129, 107, 168, 191, 210, 69, 25, 27, 165, 1 ] : Array (ZMod 239))[i.val]! := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem map_reverse : (sunReverse 21).map (Int.castRingHom (ZMod 239)) = f := by
  ext i
  rw [Polynomial.coeff_map, sunReverse_coeff]
  by_cases hi : i ≤ 21
  · rw [if_pos hi]
    change (((sunCoefficient 21 (21 - i) : ℤ) : ZMod 239)) = _
    rw [Int.cast_natCast, coeff_certificate ⟨i, by omega⟩]
    interval_cases i <;> norm_num [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · rw [if_neg hi, map_zero]
    have hz : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [cert_degree]; omega : f.natDegree < i)
    exact hz.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certified : Irreducible (OMA.S_oeis_a002893.g 21) := by
  refine irreducible_from_reverse 21 (Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 239)) (sunReverse 21) (sunReverse_monic 21) ?_)
  rw [map_reverse]
  exact cert_irred

end A002893FiniteCertificates.Degree21


namespace OMA.R_oeis_a002893_R2_H3_R1_H2_R1

/-- Larger odd composite degrees whose second binary digit is zero. -/
def H1 : Prop := ∀ n : ℕ, 27 < n → n % 4 = 1 →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) →
    Irreducible (OMA.S_oeis_a002893.g n)

/-- Larger odd composite degrees whose second binary digit is one. -/
def H2 : Prop := ∀ n : ℕ, 27 < n → n % 4 = 3 →
    (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ m : ℕ, 1 ≤ m → n ≠ 2 ^ m + 1) →
    Irreducible (OMA.S_oeis_a002893.g n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a002893_R2_H3_R1.H2 := by
  intro hOne hThree n hnOdd hnLarge hnPower hnBinary
  have hnOdd' := Nat.odd_iff.mp hnOdd
  by_cases hn : 27 < n
  · rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with hmod | hmod
    · exact hOne n hn hmod hnPower hnBinary
    · exact hThree n hn hmod hnPower hnBinary
  · have hnle : n ≤ 27 := by omega
    interval_cases n <;> first
    | exact A002893FiniteCertificates.Degree15.certified
    | exact A002893FiniteCertificates.Degree21.certified
    | (exfalso; omega)
    | exact (hnPower 3 0 (by decide) (by decide)).elim
    | exact (hnPower 5 0 (by decide) (by decide)).elim
    | exact (hnPower 7 0 (by decide) (by decide)).elim
    | exact (hnPower 3 1 (by decide) (by decide)).elim
    | exact (hnPower 11 0 (by decide) (by decide)).elim
    | exact (hnPower 13 0 (by decide) (by decide)).elim
    | exact (hnPower 17 0 (by decide) (by decide)).elim
    | exact (hnPower 19 0 (by decide) (by decide)).elim
    | exact (hnPower 23 0 (by decide) (by decide)).elim
    | exact (hnPower 5 1 (by decide) (by decide)).elim
    | exact (hnPower 3 2 (by decide) (by decide)).elim

end OMA.R_oeis_a002893_R2_H3_R1_H2_R1
