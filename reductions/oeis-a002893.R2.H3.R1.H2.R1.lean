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
  have hcard : Nat.card (ZMod p) = p := by simp only [Nat.card_zmod]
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

private theorem mk_comp_value {p : ℕ} {f a b : (ZMod p)[X]} :
    AdjoinRoot.mk f (a.comp b) = aeval (AdjoinRoot.mk f b) a := by
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, AdjoinRoot.aeval_eq]

private theorem frobenius_transport {p : ℕ} [Fact p.Prime] {f a b : (ZMod p)[X]}
    (h : AdjoinRoot.mk f (X ^ p) = AdjoinRoot.mk f b) :
    (AdjoinRoot.mk f a) ^ p = aeval (AdjoinRoot.mk f b) a := by
  rw [← map_pow, ← ZMod.expand_card, Polynomial.expand_eq_comp_X_pow, mk_comp_value, h]

private theorem frobenius_succ {p k : ℕ} {f a b : (ZMod p)[X]}
    (h : AdjoinRoot.mk f (X ^ (p ^ k)) = AdjoinRoot.mk f a)
    (hnext : (AdjoinRoot.mk f a) ^ p = AdjoinRoot.mk f b) :
    AdjoinRoot.mk f (X ^ (p ^ (k + 1))) = AdjoinRoot.mk f b := by
  rw [pow_succ, pow_mul, map_pow, h, hnext]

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

private noncomputable def basis2 : (ZMod 61)[X] :=
  X ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis2 : (AdjoinRoot.mk f X) ^ 2 = AdjoinRoot.mk f basis2 := by
  rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, pow_one]
  exact mul_residue f X X (0) basis2 (by
    dsimp only [f, basis2]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis3 : (ZMod 61)[X] :=
  X ^ 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis3 : (AdjoinRoot.mk f X) ^ 3 = AdjoinRoot.mk f basis3 := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, mk_basis2, pow_one]
  exact mul_residue f basis2 X (0) basis3 (by
    dsimp only [f, basis2, basis3]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis6 : (ZMod 61)[X] :=
  X ^ 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis6 : (AdjoinRoot.mk f X) ^ 6 = AdjoinRoot.mk f basis6 := by
  rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, mk_basis3]
  exact mul_residue f basis3 basis3 (0) basis6 (by
    dsimp only [f, basis3, basis6]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis7 : (ZMod 61)[X] :=
  X ^ 7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis7 : (AdjoinRoot.mk f X) ^ 7 = AdjoinRoot.mk f basis7 := by
  rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, mk_basis6, pow_one]
  exact mul_residue f basis6 X (0) basis7 (by
    dsimp only [f, basis6, basis7]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis14 : (ZMod 61)[X] :=
  X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis14 : (AdjoinRoot.mk f X) ^ 14 = AdjoinRoot.mk f basis14 := by
  rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, mk_basis7]
  exact mul_residue f basis7 basis7 (0) basis14 (by
    dsimp only [f, basis7, basis14]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis15 : (ZMod 61)[X] :=
  51 + 26 * X + 14 * X ^ 2 + 51 * X ^ 3 + 11 * X ^ 4 + 47 * X ^ 5 + 34 * X ^ 6 + 46 * X ^ 7 + 57 * X ^ 8 + 41 * X ^ 9 + 18 * X ^ 10 + 58 * X ^ 11 + 58 * X ^ 12 + 35 * X ^ 13 + 38 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis15 : (AdjoinRoot.mk f X) ^ 15 = AdjoinRoot.mk f basis15 := by
  rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, mk_basis14, pow_one]
  exact mul_residue f basis14 X (1) basis15 (by
    dsimp only [f, basis14, basis15]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis30 : (ZMod 61)[X] :=
  32 + 46 * X + 13 * X ^ 2 + 3 * X ^ 3 + 60 * X ^ 4 + 55 * X ^ 5 + 8 * X ^ 6 + 8 * X ^ 7 + 7 * X ^ 8 + X ^ 9 + 51 * X ^ 11 + 45 * X ^ 12 + 47 * X ^ 13 + 12 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis30 : (AdjoinRoot.mk f X) ^ 30 = AdjoinRoot.mk f basis30 := by
  rw [show (30 : ℕ) = 15 + 15 by decide, pow_add, mk_basis15]
  exact mul_residue f basis15 basis15 (19 + 5 * X + 23 * X ^ 2 + 6 * X ^ 4 + 11 * X ^ 5 + 13 * X ^ 6 + 4 * X ^ 7 + 36 * X ^ 8 + 34 * X ^ 9 + 2 * X ^ 10 + 29 * X ^ 11 + 9 * X ^ 12 + 41 * X ^ 13) basis30 (by
    dsimp only [f, basis15, basis30]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis60 : (ZMod 61)[X] :=
  45 + 58 * X + 11 * X ^ 2 + 56 * X ^ 3 + 13 * X ^ 4 + 29 * X ^ 5 + 4 * X ^ 6 + 37 * X ^ 7 + 32 * X ^ 8 + 28 * X ^ 9 + 38 * X ^ 10 + 25 * X ^ 11 + 46 * X ^ 12 + 18 * X ^ 13 + 53 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis60 : (AdjoinRoot.mk f X) ^ 60 = AdjoinRoot.mk f basis60 := by
  rw [show (60 : ℕ) = 30 + 30 by decide, pow_add, mk_basis30]
  exact mul_residue f basis30 basis30 (43 + 10 * X + 20 * X ^ 2 + 22 * X ^ 3 + 19 * X ^ 4 + 11 * X ^ 5 + 41 * X ^ 6 + 15 * X ^ 7 + 12 * X ^ 8 + 28 * X ^ 9 + 51 * X ^ 10 + X ^ 11 + 12 * X ^ 12 + 22 * X ^ 13) basis60 (by
    dsimp only [f, basis30, basis60]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def r1 : (ZMod 61)[X] :=
  19 + 20 * X + 7 * X ^ 2 + 30 * X ^ 3 + 29 * X ^ 4 + 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 8 * X ^ 8 + 9 * X ^ 9 + 6 * X ^ 10 + X ^ 11 + 49 * X ^ 12 + 10 * X ^ 13 + 19 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_r1 : (AdjoinRoot.mk f X) ^ 61 = AdjoinRoot.mk f r1 := by
  rw [show (61 : ℕ) = 60 + 1 by decide, pow_add, mk_basis60, pow_one]
  exact mul_residue f basis60 X (53) r1 (by
    dsimp only [f, basis60, r1]
    ring_nf <;> reduce_mod_char <;> ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob1 : AdjoinRoot.mk f (X ^ (61 ^ 1)) = AdjoinRoot.mk f r1 := by
  simpa only [pow_one, map_pow] using mk_r1

private noncomputable def basisPow2 : (ZMod 61)[X] :=
  46 + 55 * X + X ^ 2 + 56 * X ^ 3 + 22 * X ^ 4 + 30 * X ^ 5 + 45 * X ^ 6 + X ^ 7 + 30 * X ^ 8 + 19 * X ^ 9 + 15 * X ^ 10 + 56 * X ^ 11 + 34 * X ^ 12 + 14 * X ^ 13 + 49 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow2 : (AdjoinRoot.mk f r1) ^ 2 = AdjoinRoot.mk f basisPow2 := by
  rw [pow_two]
  exact mul_residue f r1 r1 (1 + 6 * X + 53 * X ^ 2 + X ^ 3 + 12 * X ^ 4 + 17 * X ^ 5 + 60 * X ^ 6 + 41 * X ^ 7 + X ^ 8 + 18 * X ^ 9 + 53 * X ^ 10 + 40 * X ^ 11 + 7 * X ^ 12 + 56 * X ^ 13) basisPow2 (by
    dsimp only [f, r1, basisPow2]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow3 : (ZMod 61)[X] :=
  35 + 56 * X + 10 * X ^ 2 + 19 * X ^ 3 + 33 * X ^ 4 + 34 * X ^ 5 + 22 * X ^ 6 + 30 * X ^ 7 + 8 * X ^ 8 + 44 * X ^ 9 + 49 * X ^ 10 + 28 * X ^ 11 + 27 * X ^ 12 + 29 * X ^ 13 + 51 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow3 : (AdjoinRoot.mk f r1) ^ 3 = AdjoinRoot.mk f basisPow3 := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, mk_basisPow2]
  exact mul_residue f basisPow2 r1 (29 + 4 * X + 5 * X ^ 2 + 53 * X ^ 3 + 55 * X ^ 4 + 56 * X ^ 5 + 21 * X ^ 6 + 44 * X ^ 7 + 34 * X ^ 8 + 35 * X ^ 9 + 54 * X ^ 10 + 8 * X ^ 11 + 22 * X ^ 12 + 16 * X ^ 13) basisPow3 (by
    dsimp only [f, basisPow2, r1, basisPow3]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow4 : (ZMod 61)[X] :=
  9 + 42 * X + 35 * X ^ 2 + 58 * X ^ 3 + 54 * X ^ 4 + 25 * X ^ 5 + 13 * X ^ 6 + 7 * X ^ 7 + 3 * X ^ 8 + 30 * X ^ 9 + 42 * X ^ 10 + 46 * X ^ 11 + 17 * X ^ 12 + 44 * X ^ 13 + 14 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow4 : (AdjoinRoot.mk f r1) ^ 4 = AdjoinRoot.mk f basisPow4 := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one, mk_basisPow3]
  exact mul_residue f basisPow3 r1 (29 + 28 * X + 58 * X ^ 2 + 20 * X ^ 3 + 27 * X ^ 4 + 27 * X ^ 5 + 16 * X ^ 6 + 52 * X ^ 7 + 12 * X ^ 8 + 59 * X ^ 9 + 29 * X ^ 10 + 22 * X ^ 11 + 2 * X ^ 12 + 54 * X ^ 13) basisPow4 (by
    dsimp only [f, basisPow3, r1, basisPow4]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow5 : (ZMod 61)[X] :=
  19 + 38 * X + 15 * X ^ 3 + 29 * X ^ 4 + 32 * X ^ 5 + 60 * X ^ 6 + 10 * X ^ 7 + 36 * X ^ 8 + 8 * X ^ 9 + 42 * X ^ 10 + 27 * X ^ 11 + 59 * X ^ 12 + 14 * X ^ 13 + 57 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow5 : (AdjoinRoot.mk f r1) ^ 5 = AdjoinRoot.mk f basisPow5 := by
  rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one, mk_basisPow4]
  exact mul_residue f basisPow4 r1 (3 + 53 * X + 6 * X ^ 2 + 23 * X ^ 3 + 57 * X ^ 4 + 47 * X ^ 5 + 23 * X ^ 6 + 11 * X ^ 7 + 15 * X ^ 8 + 14 * X ^ 9 + 31 * X ^ 10 + 10 * X ^ 11 + 43 * X ^ 12 + 22 * X ^ 13) basisPow5 (by
    dsimp only [f, basisPow4, r1, basisPow5]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow6 : (ZMod 61)[X] :=
  30 + 31 * X + 60 * X ^ 2 + 58 * X ^ 3 + 3 * X ^ 4 + 56 * X ^ 5 + 14 * X ^ 6 + 43 * X ^ 7 + 58 * X ^ 8 + 41 * X ^ 9 + 2 * X ^ 10 + 33 * X ^ 11 + 46 * X ^ 12 + 11 * X ^ 13 + 52 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow6 : (AdjoinRoot.mk f r1) ^ 6 = AdjoinRoot.mk f basisPow6 := by
  rw [show (6 : ℕ) = 5 + 1 by decide, pow_add, pow_one, mk_basisPow5]
  exact mul_residue f basisPow5 r1 (27 + 37 * X + 16 * X ^ 2 + 8 * X ^ 3 + 58 * X ^ 4 + 53 * X ^ 5 + 48 * X ^ 6 + 26 * X ^ 7 + 58 * X ^ 8 + 26 * X ^ 9 + 49 * X ^ 10 + 34 * X ^ 11 + 22 * X ^ 12 + 46 * X ^ 13) basisPow6 (by
    dsimp only [f, basisPow5, r1, basisPow6]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow7 : (ZMod 61)[X] :=
  27 + 49 * X + X ^ 2 + 58 * X ^ 3 + 38 * X ^ 5 + 13 * X ^ 6 + 14 * X ^ 7 + 16 * X ^ 8 + 47 * X ^ 9 + 35 * X ^ 10 + 32 * X ^ 11 + 44 * X ^ 12 + 40 * X ^ 13 + 13 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow7 : (AdjoinRoot.mk f r1) ^ 7 = AdjoinRoot.mk f basisPow7 := by
  rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, pow_one, mk_basisPow6]
  exact mul_residue f basisPow6 r1 (36 + 49 * X + 27 * X ^ 2 + 18 * X ^ 3 + 59 * X ^ 4 + 22 * X ^ 5 + 34 * X ^ 6 + 43 * X ^ 7 + 24 * X ^ 8 + 57 * X ^ 9 + 13 * X ^ 10 + 60 * X ^ 11 + 26 * X ^ 12 + 12 * X ^ 13) basisPow7 (by
    dsimp only [f, basisPow6, r1, basisPow7]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow8 : (ZMod 61)[X] :=
  13 + 9 * X + 9 * X ^ 2 + 3 * X ^ 3 + 29 * X ^ 4 + 20 * X ^ 5 + 2 * X ^ 6 + 49 * X ^ 7 + 13 * X ^ 8 + 20 * X ^ 9 + 2 * X ^ 10 + 57 * X ^ 11 + 60 * X ^ 12 + 51 * X ^ 13 + 60 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow8 : (AdjoinRoot.mk f r1) ^ 8 = AdjoinRoot.mk f basisPow8 := by
  rw [show (8 : ℕ) = 7 + 1 by decide, pow_add, pow_one, mk_basisPow7]
  exact mul_residue f basisPow7 r1 (50 + 20 * X + 2 * X ^ 2 + 3 * X ^ 3 + 37 * X ^ 4 + 46 * X ^ 5 + 34 * X ^ 6 + 33 * X ^ 7 + 17 * X ^ 8 + 46 * X ^ 9 + 28 * X ^ 10 + 53 * X ^ 11 + 28 * X ^ 12 + 3 * X ^ 13) basisPow8 (by
    dsimp only [f, basisPow7, r1, basisPow8]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow9 : (ZMod 61)[X] :=
  19 + 60 * X + 28 * X ^ 2 + 23 * X ^ 3 + 58 * X ^ 4 + 54 * X ^ 5 + 27 * X ^ 6 + 21 * X ^ 7 + 51 * X ^ 8 + 31 * X ^ 9 + X ^ 10 + 50 * X ^ 11 + 27 * X ^ 12 + 54 * X ^ 13 + 4 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow9 : (AdjoinRoot.mk f r1) ^ 9 = AdjoinRoot.mk f basisPow9 := by
  rw [show (9 : ℕ) = 8 + 1 by decide, pow_add, pow_one, mk_basisPow8]
  exact mul_residue f basisPow8 r1 (35 + 5 * X ^ 2 + 2 * X ^ 3 + 55 * X ^ 4 + 28 * X ^ 5 + 19 * X ^ 6 + 53 * X ^ 7 + 35 * X ^ 8 + 23 * X ^ 9 + 51 * X ^ 10 + 60 * X ^ 11 + 54 * X ^ 12 + 42 * X ^ 13) basisPow9 (by
    dsimp only [f, basisPow8, r1, basisPow9]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow10 : (ZMod 61)[X] :=
  7 + 49 * X + 18 * X ^ 2 + 36 * X ^ 3 + 25 * X ^ 4 + 15 * X ^ 5 + 56 * X ^ 6 + 9 * X ^ 7 + 60 * X ^ 8 + 29 * X ^ 9 + 40 * X ^ 10 + 25 * X ^ 11 + 53 * X ^ 12 + 10 * X ^ 13 + 30 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow10 : (AdjoinRoot.mk f r1) ^ 10 = AdjoinRoot.mk f basisPow10 := by
  rw [show (10 : ℕ) = 9 + 1 by decide, pow_add, pow_one, mk_basisPow9]
  exact mul_residue f basisPow9 r1 (11 + 11 * X + 3 * X ^ 2 + 6 * X ^ 3 + 45 * X ^ 4 + 6 * X ^ 5 + 17 * X ^ 6 + 18 * X ^ 7 + 10 * X ^ 8 + 41 * X ^ 9 + 7 * X ^ 10 + 14 * X ^ 11 + 50 * X ^ 12 + 15 * X ^ 13) basisPow10 (by
    dsimp only [f, basisPow9, r1, basisPow10]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow11 : (ZMod 61)[X] :=
  42 + 29 * X + 44 * X ^ 2 + 27 * X ^ 3 + 28 * X ^ 4 + 4 * X ^ 5 + 43 * X ^ 6 + 47 * X ^ 7 + 35 * X ^ 8 + 25 * X ^ 9 + 43 * X ^ 10 + 28 * X ^ 11 + 60 * X ^ 12 + X ^ 13 + 6 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow11 : (AdjoinRoot.mk f r1) ^ 11 = AdjoinRoot.mk f basisPow11 := by
  rw [show (11 : ℕ) = 10 + 1 by decide, pow_add, pow_one, mk_basisPow10]
  exact mul_residue f basisPow10 r1 (3 + 51 * X + 56 * X ^ 2 + 5 * X ^ 3 + 17 * X ^ 4 + 7 * X ^ 5 + 21 * X ^ 6 + 18 * X ^ 7 + 31 * X ^ 8 + 5 * X ^ 9 + 55 * X ^ 10 + 40 * X ^ 11 + 7 * X ^ 12 + 21 * X ^ 13) basisPow11 (by
    dsimp only [f, basisPow10, r1, basisPow11]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow12 : (ZMod 61)[X] :=
  39 + 55 * X + 10 * X ^ 2 + 20 * X ^ 3 + 37 * X ^ 4 + 19 * X ^ 5 + 57 * X ^ 6 + 23 * X ^ 7 + 37 * X ^ 8 + 27 * X ^ 9 + 11 * X ^ 10 + 15 * X ^ 11 + 58 * X ^ 12 + 41 * X ^ 13 + 55 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow12 : (AdjoinRoot.mk f r1) ^ 12 = AdjoinRoot.mk f basisPow12 := by
  rw [show (12 : ℕ) = 11 + 1 by decide, pow_add, pow_one, mk_basisPow11]
  exact mul_residue f basisPow11 r1 (21 + 54 * X + 47 * X ^ 2 + 9 * X ^ 3 + 11 * X ^ 4 + 59 * X ^ 5 + 20 * X ^ 6 + 9 * X ^ 7 + 10 * X ^ 8 + 41 * X ^ 9 + 39 * X ^ 10 + 56 * X ^ 11 + 19 * X ^ 12 + 53 * X ^ 13) basisPow12 (by
    dsimp only [f, basisPow11, r1, basisPow12]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow13 : (ZMod 61)[X] :=
  37 + 6 * X + 42 * X ^ 2 + 44 * X ^ 3 + 41 * X ^ 4 + 27 * X ^ 5 + 50 * X ^ 6 + 45 * X ^ 7 + 52 * X ^ 8 + 20 * X ^ 9 + 47 * X ^ 10 + 51 * X ^ 11 + 49 * X ^ 12 + 11 * X ^ 13 + 24 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow13 : (AdjoinRoot.mk f r1) ^ 13 = AdjoinRoot.mk f basisPow13 := by
  rw [show (13 : ℕ) = 12 + 1 by decide, pow_add, pow_one, mk_basisPow12]
  exact mul_residue f basisPow12 r1 (46 + 27 * X + 24 * X ^ 3 + 32 * X ^ 4 + 57 * X ^ 5 + 3 * X ^ 6 + 54 * X ^ 7 + 41 * X ^ 8 + 50 * X ^ 9 + 22 * X ^ 10 + 51 * X ^ 11 + 47 * X ^ 12 + 8 * X ^ 13) basisPow13 (by
    dsimp only [f, basisPow12, r1, basisPow13]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow14 : (ZMod 61)[X] :=
  41 + 8 * X + 17 * X ^ 2 + 8 * X ^ 3 + 28 * X ^ 4 + 17 * X ^ 5 + 4 * X ^ 6 + 55 * X ^ 7 + 52 * X ^ 8 + 22 * X ^ 9 + 11 * X ^ 10 + 3 * X ^ 11 + 41 * X ^ 12 + 56 * X ^ 13 + 30 * X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow14 : (AdjoinRoot.mk f r1) ^ 14 = AdjoinRoot.mk f basisPow14 := by
  rw [show (14 : ℕ) = 13 + 1 by decide, pow_add, pow_one, mk_basisPow13]
  exact mul_residue f basisPow13 r1 (54 + 42 * X + 8 * X ^ 2 + 27 * X ^ 3 + 14 * X ^ 4 + 6 * X ^ 5 + 5 * X ^ 6 + 21 * X ^ 7 + 46 * X ^ 8 + 12 * X ^ 9 + 30 * X ^ 10 + 11 * X ^ 11 + 26 * X ^ 12 + 29 * X ^ 13) basisPow14 (by
    dsimp only [f, basisPow13, r1, basisPow14]
    ring_nf <;> reduce_mod_char <;> ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step2 : (AdjoinRoot.mk f r1) ^ 61 = AdjoinRoot.mk f r2 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r1 = AdjoinRoot.mk f (19 + 20 * r1 + 7 * basisPow2 + 30 * basisPow3 + 29 * basisPow4 + 3 * basisPow5 + basisPow6 + 2 * basisPow7 + 8 * basisPow8 + 9 * basisPow9 + 6 * basisPow10 + basisPow11 + 49 * basisPow12 + 10 * basisPow13 + 19 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (19 + 20 * X + 7 * X ^ 2 + 30 * X ^ 3 + 29 * X ^ 4 + 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + 8 * X ^ 8 + 9 * X ^ 9 + 6 * X ^ 10 + X ^ 11 + 49 * X ^ 12 + 10 * X ^ 13 + 19 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, r2]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob2 : AdjoinRoot.mk f (X ^ (61 ^ 2)) = AdjoinRoot.mk f r2 := by
  exact frobenius_succ (k := 1) frob1 step2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step3 : (AdjoinRoot.mk f r2) ^ 61 = AdjoinRoot.mk f r3 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r2 = AdjoinRoot.mk f (41 + 21 * r1 + 19 * basisPow3 + 52 * basisPow4 + 54 * basisPow5 + 48 * basisPow6 + 41 * basisPow7 + 50 * basisPow8 + 56 * basisPow9 + basisPow10 + 26 * basisPow11 + 53 * basisPow12 + 5 * basisPow13 + 39 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (41 + 21 * X + 19 * X ^ 3 + 52 * X ^ 4 + 54 * X ^ 5 + 48 * X ^ 6 + 41 * X ^ 7 + 50 * X ^ 8 + 56 * X ^ 9 + X ^ 10 + 26 * X ^ 11 + 53 * X ^ 12 + 5 * X ^ 13 + 39 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, r3]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob3 : AdjoinRoot.mk f (X ^ (61 ^ 3)) = AdjoinRoot.mk f r3 := by
  exact frobenius_succ (k := 2) frob2 step3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step4 : (AdjoinRoot.mk f r3) ^ 61 = AdjoinRoot.mk f r4 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r3 = AdjoinRoot.mk f (37 + 7 * r1 + 23 * basisPow2 + 22 * basisPow3 + 6 * basisPow4 + 23 * basisPow5 + 34 * basisPow7 + 6 * basisPow8 + 28 * basisPow9 + 24 * basisPow10 + 46 * basisPow11 + 49 * basisPow12 + 13 * basisPow13 + 19 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (37 + 7 * X + 23 * X ^ 2 + 22 * X ^ 3 + 6 * X ^ 4 + 23 * X ^ 5 + 34 * X ^ 7 + 6 * X ^ 8 + 28 * X ^ 9 + 24 * X ^ 10 + 46 * X ^ 11 + 49 * X ^ 12 + 13 * X ^ 13 + 19 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, r4]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob4 : AdjoinRoot.mk f (X ^ (61 ^ 4)) = AdjoinRoot.mk f r4 := by
  exact frobenius_succ (k := 3) frob3 step4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step5 : (AdjoinRoot.mk f r4) ^ 61 = AdjoinRoot.mk f r5 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r4 = AdjoinRoot.mk f (16 + 32 * r1 + 4 * basisPow2 + 25 * basisPow3 + 23 * basisPow4 + 37 * basisPow5 + 55 * basisPow6 + 20 * basisPow7 + 36 * basisPow8 + 30 * basisPow9 + 36 * basisPow10 + 14 * basisPow11 + 50 * basisPow12 + 53 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (16 + 32 * X + 4 * X ^ 2 + 25 * X ^ 3 + 23 * X ^ 4 + 37 * X ^ 5 + 55 * X ^ 6 + 20 * X ^ 7 + 36 * X ^ 8 + 30 * X ^ 9 + 36 * X ^ 10 + 14 * X ^ 11 + 50 * X ^ 12 + 53 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow14]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow14, r5]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob5 : AdjoinRoot.mk f (X ^ (61 ^ 5)) = AdjoinRoot.mk f r5 := by
  exact frobenius_succ (k := 4) frob4 step5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step6 : (AdjoinRoot.mk f r5) ^ 61 = AdjoinRoot.mk f r6 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r5 = AdjoinRoot.mk f (48 + 23 * r1 + 14 * basisPow2 + 21 * basisPow3 + 19 * basisPow4 + 45 * basisPow5 + 15 * basisPow6 + 28 * basisPow7 + 40 * basisPow8 + 42 * basisPow9 + 32 * basisPow10 + 58 * basisPow11 + 13 * basisPow13 + 42 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (48 + 23 * X + 14 * X ^ 2 + 21 * X ^ 3 + 19 * X ^ 4 + 45 * X ^ 5 + 15 * X ^ 6 + 28 * X ^ 7 + 40 * X ^ 8 + 42 * X ^ 9 + 32 * X ^ 10 + 58 * X ^ 11 + 13 * X ^ 13 + 42 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow13, basisPow14, r6]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob6 : AdjoinRoot.mk f (X ^ (61 ^ 6)) = AdjoinRoot.mk f r6 := by
  exact frobenius_succ (k := 5) frob5 step6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step7 : (AdjoinRoot.mk f r6) ^ 61 = AdjoinRoot.mk f r7 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r6 = AdjoinRoot.mk f (29 + 58 * r1 + 33 * basisPow2 + 59 * basisPow3 + 46 * basisPow5 + 35 * basisPow6 + 20 * basisPow7 + 2 * basisPow8 + 40 * basisPow9 + 40 * basisPow10 + 24 * basisPow11 + 22 * basisPow12 + 48 * basisPow13 + 27 * basisPow14) := by
    change aeval (AdjoinRoot.mk f r1) (29 + 58 * X + 33 * X ^ 2 + 59 * X ^ 3 + 46 * X ^ 5 + 35 * X ^ 6 + 20 * X ^ 7 + 2 * X ^ 8 + 40 * X ^ 9 + 40 * X ^ 10 + 24 * X ^ 11 + 22 * X ^ 12 + 48 * X ^ 13 + 27 * X ^ 14) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, r7]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob7 : AdjoinRoot.mk f (X ^ (61 ^ 7)) = AdjoinRoot.mk f r7 := by
  exact frobenius_succ (k := 6) frob6 step7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime7 : IsCoprime f (X ^ (61 ^ 7) - X) := by
  refine coprime_of_remainder (r := r7 - X) ?_ ?_
  · simp only [map_sub, frob7]
  · refine ⟨55 + 45 * X + 55 * X ^ 2 + 40 * X ^ 3 + 29 * X ^ 4 + 40 * X ^ 5 + 24 * X ^ 6 + 20 * X ^ 7 + 58 * X ^ 8 + 46 * X ^ 9 + 14 * X ^ 10 + 53 * X ^ 11 + 25 * X ^ 12 + 44 * X ^ 13, 54 + 21 * X + 16 * X ^ 2 + 5 * X ^ 3 + 28 * X ^ 4 + 33 * X ^ 5 + 27 * X ^ 6 + 6 * X ^ 7 + 6 * X ^ 8 + 16 * X ^ 9 + 42 * X ^ 10 + 26 * X ^ 11 + 50 * X ^ 12 + 42 * X ^ 13 + 12 * X ^ 14, ?_⟩
    dsimp only [f, r7]
    ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_degree : f.natDegree = 15 := by
  unfold f
  compute_degree!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_monic : f.Monic := by
  unfold f
  monicity!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
set_option maxHeartbeats 6000000 in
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
set_option maxHeartbeats 6000000 in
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

private noncomputable def basis2 : (ZMod 239)[X] :=
  X ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis2 : (AdjoinRoot.mk f X) ^ 2 = AdjoinRoot.mk f basis2 := by
  rw [show (2 : ℕ) = 1 + 1 by decide, pow_add, pow_one]
  exact mul_residue f X X (0) basis2 (by
    dsimp only [f, basis2]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis3 : (ZMod 239)[X] :=
  X ^ 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis3 : (AdjoinRoot.mk f X) ^ 3 = AdjoinRoot.mk f basis3 := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, mk_basis2, pow_one]
  exact mul_residue f basis2 X (0) basis3 (by
    dsimp only [f, basis2, basis3]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis6 : (ZMod 239)[X] :=
  X ^ 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis6 : (AdjoinRoot.mk f X) ^ 6 = AdjoinRoot.mk f basis6 := by
  rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, mk_basis3]
  exact mul_residue f basis3 basis3 (0) basis6 (by
    dsimp only [f, basis3, basis6]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis7 : (ZMod 239)[X] :=
  X ^ 7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis7 : (AdjoinRoot.mk f X) ^ 7 = AdjoinRoot.mk f basis7 := by
  rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, mk_basis6, pow_one]
  exact mul_residue f basis6 X (0) basis7 (by
    dsimp only [f, basis6, basis7]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis14 : (ZMod 239)[X] :=
  X ^ 14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis14 : (AdjoinRoot.mk f X) ^ 14 = AdjoinRoot.mk f basis14 := by
  rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, mk_basis7]
  exact mul_residue f basis7 basis7 (0) basis14 (by
    dsimp only [f, basis7, basis14]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis28 : (ZMod 239)[X] :=
  9 + 65 * X + 82 * X ^ 2 + 177 * X ^ 3 + 67 * X ^ 4 + 112 * X ^ 5 + 44 * X ^ 6 + 204 * X ^ 7 + 177 * X ^ 8 + 231 * X ^ 9 + 93 * X ^ 10 + 228 * X ^ 11 + 223 * X ^ 12 + 42 * X ^ 13 + 190 * X ^ 14 + 187 * X ^ 15 + 96 * X ^ 16 + 107 * X ^ 17 + 9 * X ^ 18 + 49 * X ^ 19 + 51 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis28 : (AdjoinRoot.mk f X) ^ 28 = AdjoinRoot.mk f basis28 := by
  rw [show (28 : ℕ) = 14 + 14 by decide, pow_add, mk_basis14]
  exact mul_residue f basis14 basis14 (38 + 49 * X + 131 * X ^ 2 + 58 * X ^ 3 + 161 * X ^ 4 + 191 * X ^ 5 + 74 * X ^ 6 + X ^ 7) basis28 (by
    dsimp only [f, basis14, basis28]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis29 : (ZMod 239)[X] :=
  119 + 56 * X + 69 * X ^ 2 + 172 * X ^ 3 + 14 * X ^ 4 + 12 * X ^ 5 + 125 * X ^ 6 + 149 * X ^ 7 + 216 * X ^ 8 + 61 * X ^ 9 + 54 * X ^ 10 + 132 * X ^ 11 + 102 * X ^ 12 + 24 * X ^ 13 + 78 * X ^ 14 + 9 * X ^ 15 + 232 * X ^ 16 + 162 * X ^ 17 + 27 * X ^ 18 + 66 * X ^ 19 + 238 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis29 : (AdjoinRoot.mk f X) ^ 29 = AdjoinRoot.mk f basis29 := by
  rw [show (29 : ℕ) = 28 + 1 by decide, pow_add, mk_basis28, pow_one]
  exact mul_residue f basis28 X (51) basis29 (by
    dsimp only [f, basis28, basis29]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis58 : (ZMod 239)[X] :=
  113 + 16 * X + 41 * X ^ 2 + 20 * X ^ 3 + 146 * X ^ 4 + 137 * X ^ 5 + 226 * X ^ 6 + 152 * X ^ 7 + 104 * X ^ 8 + 124 * X ^ 9 + 191 * X ^ 10 + 186 * X ^ 11 + 64 * X ^ 12 + 70 * X ^ 13 + 9 * X ^ 14 + 46 * X ^ 15 + 15 * X ^ 16 + 110 * X ^ 17 + 189 * X ^ 18 + 26 * X ^ 19 + 64 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis58 : (AdjoinRoot.mk f X) ^ 58 = AdjoinRoot.mk f basis58 := by
  rw [show (58 : ℕ) = 29 + 29 by decide, pow_add, mk_basis29]
  exact mul_residue f basis29 basis29 (91 + 15 * X + 90 * X ^ 2 + 152 * X ^ 3 + 7 * X ^ 4 + 212 * X ^ 5 + 110 * X ^ 6 + 3 * X ^ 7 + 227 * X ^ 8 + 134 * X ^ 9 + 161 * X ^ 10 + 212 * X ^ 11 + 227 * X ^ 12 + 238 * X ^ 13 + 120 * X ^ 14 + 20 * X ^ 15 + 177 * X ^ 16 + 222 * X ^ 17 + 181 * X ^ 18 + X ^ 19) basis58 (by
    dsimp only [f, basis29, basis58]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis59 : (ZMod 239)[X] :=
  229 + 97 * X + 96 * X ^ 2 + 168 * X ^ 3 + 106 * X ^ 4 + 2 * X ^ 5 + 158 * X ^ 6 + 175 * X ^ 7 + 153 * X ^ 8 + 174 * X ^ 9 + 169 * X ^ 10 + 15 * X ^ 11 + 56 * X ^ 12 + 147 * X ^ 13 + 73 * X ^ 14 + 213 * X ^ 15 + 229 * X ^ 16 + 140 * X ^ 17 + 183 * X ^ 18 + 134 * X ^ 19 + 221 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis59 : (AdjoinRoot.mk f X) ^ 59 = AdjoinRoot.mk f basis59 := by
  rw [show (59 : ℕ) = 58 + 1 by decide, pow_add, mk_basis58, pow_one]
  exact mul_residue f basis58 X (64) basis59 (by
    dsimp only [f, basis58, basis59]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis118 : (ZMod 239)[X] :=
  74 + 11 * X + 40 * X ^ 2 + 199 * X ^ 3 + 15 * X ^ 4 + 98 * X ^ 5 + 151 * X ^ 6 + 99 * X ^ 7 + 165 * X ^ 8 + 11 * X ^ 9 + 10 * X ^ 10 + 174 * X ^ 11 + 168 * X ^ 12 + 75 * X ^ 13 + 144 * X ^ 14 + 228 * X ^ 15 + 57 * X ^ 16 + 78 * X ^ 17 + 96 * X ^ 18 + 123 * X ^ 19 + X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis118 : (AdjoinRoot.mk f X) ^ 118 = AdjoinRoot.mk f basis118 := by
  rw [show (118 : ℕ) = 59 + 59 by decide, pow_add, mk_basis59]
  exact mul_residue f basis59 basis59 (23 + 96 * X + 143 * X ^ 2 + 46 * X ^ 3 + 91 * X ^ 4 + 7 * X ^ 5 + 99 * X ^ 6 + 107 * X ^ 7 + 41 * X ^ 8 + 14 * X ^ 9 + 202 * X ^ 10 + 30 * X ^ 12 + 18 * X ^ 13 + 201 * X ^ 14 + 38 * X ^ 15 + 3 * X ^ 16 + 208 * X ^ 17 + 32 * X ^ 18 + 85 * X ^ 19) basis118 (by
    dsimp only [f, basis59, basis118]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis119 : (ZMod 239)[X] :=
  82 + 14 * X + 72 * X ^ 2 + 98 * X ^ 3 + 163 * X ^ 4 + 192 * X ^ 5 + 117 * X ^ 6 + 139 * X ^ 7 + 43 * X ^ 8 + 69 * X ^ 9 + 120 * X ^ 10 + 67 * X ^ 11 + 45 * X ^ 12 + 61 * X ^ 13 + 146 * X ^ 14 + 192 * X ^ 15 + 18 * X ^ 16 + 227 * X ^ 17 + 53 * X ^ 18 + 69 * X ^ 19 + 197 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis119 : (AdjoinRoot.mk f X) ^ 119 = AdjoinRoot.mk f basis119 := by
  rw [show (119 : ℕ) = 118 + 1 by decide, pow_add, mk_basis118, pow_one]
  exact mul_residue f basis118 X (1) basis119 (by
    dsimp only [f, basis118, basis119]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basis238 : (ZMod 239)[X] :=
  28 + 81 * X + 158 * X ^ 2 + 69 * X ^ 3 + 127 * X ^ 4 + 232 * X ^ 5 + 174 * X ^ 6 + 143 * X ^ 7 + 229 * X ^ 8 + 178 * X ^ 9 + 54 * X ^ 10 + 33 * X ^ 11 + 47 * X ^ 12 + 165 * X ^ 13 + 203 * X ^ 14 + 117 * X ^ 15 + 118 * X ^ 16 + 140 * X ^ 17 + 197 * X ^ 18 + 155 * X ^ 19 + 172 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basis238 : (AdjoinRoot.mk f X) ^ 238 = AdjoinRoot.mk f basis238 := by
  rw [show (238 : ℕ) = 119 + 119 by decide, pow_add, mk_basis119]
  exact mul_residue f basis119 basis119 (169 + 187 * X + 196 * X ^ 2 + 178 * X ^ 3 + 196 * X ^ 4 + 167 * X ^ 5 + 122 * X ^ 6 + 55 * X ^ 7 + 167 * X ^ 8 + 45 * X ^ 9 + 42 * X ^ 10 + 194 * X ^ 11 + 15 * X ^ 12 + 163 * X ^ 13 + 130 * X ^ 14 + 189 * X ^ 15 + 202 * X ^ 16 + 105 * X ^ 17 + 221 * X ^ 18 + 91 * X ^ 19) basis238 (by
    dsimp only [f, basis119, basis238]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def r1 : (ZMod 239)[X] :=
  3 + 224 * X + 57 * X ^ 2 + 96 * X ^ 3 + 91 * X ^ 4 + 218 * X ^ 5 + 154 * X ^ 6 + 22 * X ^ 7 + 71 * X ^ 8 + 208 * X ^ 9 + 45 * X ^ 10 + 59 * X ^ 11 + 72 * X ^ 12 + 46 * X ^ 13 + 188 * X ^ 14 + 94 * X ^ 15 + 86 * X ^ 16 + 200 * X ^ 17 + 142 * X ^ 18 + 94 * X ^ 19 + 216 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_r1 : (AdjoinRoot.mk f X) ^ 239 = AdjoinRoot.mk f r1 := by
  rw [show (239 : ℕ) = 238 + 1 by decide, pow_add, mk_basis238, pow_one]
  exact mul_residue f basis238 X (172) r1 (by
    dsimp only [f, basis238, r1]
    ring_nf <;> reduce_mod_char <;> ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob1 : AdjoinRoot.mk f (X ^ (239 ^ 1)) = AdjoinRoot.mk f r1 := by
  simpa only [pow_one, map_pow] using mk_r1

private noncomputable def basisPow2 : (ZMod 239)[X] :=
  218 + 182 * X + 178 * X ^ 2 + 42 * X ^ 3 + 26 * X ^ 4 + 73 * X ^ 5 + 56 * X ^ 6 + 153 * X ^ 7 + 52 * X ^ 8 + 189 * X ^ 9 + 54 * X ^ 10 + 162 * X ^ 11 + 34 * X ^ 12 + 203 * X ^ 13 + 170 * X ^ 14 + 70 * X ^ 15 + 129 * X ^ 16 + 105 * X ^ 18 + 212 * X ^ 19 + 6 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow2 : (AdjoinRoot.mk f r1) ^ 2 = AdjoinRoot.mk f basisPow2 := by
  rw [pow_two]
  exact mul_residue f r1 r1 (192 + 103 * X + 228 * X ^ 2 + 199 * X ^ 3 + 236 * X ^ 4 + 230 * X ^ 5 + 148 * X ^ 6 + 111 * X ^ 7 + 182 * X ^ 8 + 115 * X ^ 9 + 80 * X ^ 10 + 197 * X ^ 11 + 53 * X ^ 12 + 3 * X ^ 13 + 65 * X ^ 14 + 33 * X ^ 15 + 84 * X ^ 16 + 140 * X ^ 17 + 167 * X ^ 18 + 51 * X ^ 19) basisPow2 (by
    dsimp only [f, r1, basisPow2]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow3 : (ZMod 239)[X] :=
  227 + 52 * X + 66 * X ^ 2 + 9 * X ^ 3 + 22 * X ^ 4 + 225 * X ^ 5 + 140 * X ^ 6 + 112 * X ^ 7 + 24 * X ^ 8 + 50 * X ^ 9 + 134 * X ^ 10 + 84 * X ^ 11 + 11 * X ^ 12 + 107 * X ^ 13 + 73 * X ^ 14 + 224 * X ^ 15 + 190 * X ^ 16 + 226 * X ^ 17 + 3 * X ^ 18 + 214 * X ^ 19 + 73 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow3 : (AdjoinRoot.mk f r1) ^ 3 = AdjoinRoot.mk f basisPow3 := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, mk_basisPow2]
  exact mul_residue f basisPow2 r1 (56 + 69 * X + 188 * X ^ 2 + 209 * X ^ 3 + 70 * X ^ 4 + 54 * X ^ 5 + 90 * X ^ 6 + 26 * X ^ 7 + 151 * X ^ 8 + 25 * X ^ 9 + 190 * X ^ 10 + 170 * X ^ 11 + 169 * X ^ 12 + 55 * X ^ 13 + 53 * X ^ 14 + 90 * X ^ 15 + 133 * X ^ 16 + 110 * X ^ 17 + 55 * X ^ 18 + 101 * X ^ 19) basisPow3 (by
    dsimp only [f, basisPow2, r1, basisPow3]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow4 : (ZMod 239)[X] :=
  41 + 134 * X + 26 * X ^ 2 + 225 * X ^ 3 + 60 * X ^ 4 + 91 * X ^ 5 + 221 * X ^ 6 + 130 * X ^ 7 + 92 * X ^ 8 + 172 * X ^ 9 + 175 * X ^ 10 + 75 * X ^ 11 + 149 * X ^ 12 + 5 * X ^ 13 + 196 * X ^ 14 + 214 * X ^ 15 + 101 * X ^ 16 + 90 * X ^ 17 + 104 * X ^ 18 + 224 * X ^ 19 + 198 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow4 : (AdjoinRoot.mk f r1) ^ 4 = AdjoinRoot.mk f basisPow4 := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one, mk_basisPow3]
  exact mul_residue f basisPow3 r1 (33 + 45 * X + 97 * X ^ 2 + 196 * X ^ 3 + 32 * X ^ 4 + 24 * X ^ 5 + 159 * X ^ 6 + 190 * X ^ 7 + 94 * X ^ 8 + 194 * X ^ 9 + 85 * X ^ 10 + 125 * X ^ 11 + 222 * X ^ 12 + 58 * X ^ 13 + 203 * X ^ 14 + 76 * X ^ 15 + 138 * X ^ 16 + 30 * X ^ 17 + 62 * X ^ 18 + 233 * X ^ 19) basisPow4 (by
    dsimp only [f, basisPow3, r1, basisPow4]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow5 : (ZMod 239)[X] :=
  7 + 127 * X + 138 * X ^ 2 + 8 * X ^ 3 + 25 * X ^ 4 + 237 * X ^ 5 + 17 * X ^ 6 + 125 * X ^ 7 + 218 * X ^ 8 + 44 * X ^ 9 + 170 * X ^ 10 + 193 * X ^ 11 + 193 * X ^ 12 + 206 * X ^ 13 + 219 * X ^ 14 + 180 * X ^ 15 + 183 * X ^ 16 + 3 * X ^ 17 + 165 * X ^ 18 + 65 * X ^ 19 + 90 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow5 : (AdjoinRoot.mk f r1) ^ 5 = AdjoinRoot.mk f basisPow5 := by
  rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one, mk_basisPow4]
  exact mul_residue f basisPow4 r1 (121 + 116 * X + 149 * X ^ 2 + 87 * X ^ 3 + 40 * X ^ 4 + 133 * X ^ 5 + 78 * X ^ 6 + 102 * X ^ 7 + 136 * X ^ 8 + 40 * X ^ 9 + 195 * X ^ 10 + 143 * X ^ 11 + 33 * X ^ 12 + 226 * X ^ 13 + 92 * X ^ 14 + 145 * X ^ 15 + 44 * X ^ 16 + 209 * X ^ 17 + 70 * X ^ 18 + 226 * X ^ 19) basisPow5 (by
    dsimp only [f, basisPow4, r1, basisPow5]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow6 : (ZMod 239)[X] :=
  42 + 229 * X + 147 * X ^ 2 + 179 * X ^ 3 + 196 * X ^ 4 + 156 * X ^ 5 + 20 * X ^ 6 + 67 * X ^ 7 + 107 * X ^ 8 + 72 * X ^ 9 + 212 * X ^ 10 + 144 * X ^ 11 + 19 * X ^ 12 + 130 * X ^ 13 + 141 * X ^ 14 + 159 * X ^ 15 + 2 * X ^ 16 + 159 * X ^ 17 + 219 * X ^ 18 + 34 * X ^ 19 + 143 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow6 : (AdjoinRoot.mk f r1) ^ 6 = AdjoinRoot.mk f basisPow6 := by
  rw [show (6 : ℕ) = 5 + 1 by decide, pow_add, pow_one, mk_basisPow5]
  exact mul_residue f basisPow5 r1 (9 + 143 * X + 183 * X ^ 2 + 48 * X ^ 3 + 179 * X ^ 4 + 135 * X ^ 5 + 18 * X ^ 6 + 228 * X ^ 7 + 154 * X ^ 8 + 147 * X ^ 9 + 4 * X ^ 10 + 68 * X ^ 11 + 223 * X ^ 12 + 182 * X ^ 13 + 194 * X ^ 14 + 60 * X ^ 15 + 10 * X ^ 16 + 100 * X ^ 17 + 53 * X ^ 18 + 81 * X ^ 19) basisPow6 (by
    dsimp only [f, basisPow5, r1, basisPow6]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow7 : (ZMod 239)[X] :=
  92 + 44 * X + 31 * X ^ 2 + 152 * X ^ 3 + 90 * X ^ 4 + 102 * X ^ 5 + 173 * X ^ 6 + 171 * X ^ 7 + 27 * X ^ 8 + 121 * X ^ 9 + X ^ 10 + 37 * X ^ 11 + 19 * X ^ 12 + 178 * X ^ 13 + 83 * X ^ 14 + 109 * X ^ 15 + 46 * X ^ 16 + 72 * X ^ 17 + 231 * X ^ 18 + 197 * X ^ 19 + 99 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow7 : (AdjoinRoot.mk f r1) ^ 7 = AdjoinRoot.mk f basisPow7 := by
  rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, pow_one, mk_basisPow6]
  exact mul_residue f basisPow6 r1 (122 + 127 * X + 176 * X ^ 2 + 30 * X ^ 3 + 234 * X ^ 4 + 2 * X ^ 5 + 201 * X ^ 6 + 195 * X ^ 7 + 89 * X ^ 8 + 139 * X ^ 9 + 73 * X ^ 10 + 238 * X ^ 11 + 44 * X ^ 12 + 236 * X ^ 13 + 170 * X ^ 14 + 177 * X ^ 15 + 167 * X ^ 16 + 154 * X ^ 17 + 148 * X ^ 18 + 57 * X ^ 19) basisPow7 (by
    dsimp only [f, basisPow6, r1, basisPow7]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow8 : (ZMod 239)[X] :=
  189 + 96 * X + 7 * X ^ 2 + 182 * X ^ 3 + 36 * X ^ 4 + 83 * X ^ 5 + 150 * X ^ 6 + 212 * X ^ 7 + 48 * X ^ 8 + 76 * X ^ 9 + 68 * X ^ 10 + 144 * X ^ 11 + 218 * X ^ 12 + 108 * X ^ 13 + 171 * X ^ 14 + 170 * X ^ 15 + 218 * X ^ 16 + 229 * X ^ 17 + 182 * X ^ 18 + 93 * X ^ 19 + 125 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow8 : (AdjoinRoot.mk f r1) ^ 8 = AdjoinRoot.mk f basisPow8 := by
  rw [show (8 : ℕ) = 7 + 1 by decide, pow_add, pow_one, mk_basisPow7]
  exact mul_residue f basisPow7 r1 (31 + 144 * X + 174 * X ^ 2 + 180 * X ^ 3 + 99 * X ^ 4 + 78 * X ^ 5 + 224 * X ^ 6 + 49 * X ^ 7 + 92 * X ^ 8 + 168 * X ^ 9 + 182 * X ^ 10 + 225 * X ^ 11 + 76 * X ^ 12 + 25 * X ^ 13 + 9 * X ^ 14 + 151 * X ^ 15 + 49 * X ^ 16 + 198 * X ^ 17 + 231 * X ^ 18 + 113 * X ^ 19) basisPow8 (by
    dsimp only [f, basisPow7, r1, basisPow8]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow9 : (ZMod 239)[X] :=
  20 + 19 * X + 41 * X ^ 2 + 217 * X ^ 3 + 37 * X ^ 4 + 172 * X ^ 5 + 206 * X ^ 6 + 99 * X ^ 7 + 89 * X ^ 8 + 19 * X ^ 9 + 171 * X ^ 10 + 194 * X ^ 11 + 200 * X ^ 12 + 138 * X ^ 13 + 107 * X ^ 14 + 109 * X ^ 15 + 86 * X ^ 16 + 142 * X ^ 17 + 113 * X ^ 18 + 22 * X ^ 19 + 133 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow9 : (AdjoinRoot.mk f r1) ^ 9 = AdjoinRoot.mk f basisPow9 := by
  rw [show (9 : ℕ) = 8 + 1 by decide, pow_add, pow_one, mk_basisPow8]
  exact mul_residue f basisPow8 r1 (107 + 232 * X + 99 * X ^ 2 + 163 * X ^ 3 + 7 * X ^ 4 + 28 * X ^ 5 + 78 * X ^ 6 + 192 * X ^ 7 + 45 * X ^ 8 + 5 * X ^ 9 + 80 * X ^ 10 + 45 * X ^ 11 + 94 * X ^ 12 + 85 * X ^ 13 + 168 * X ^ 14 + 129 * X ^ 15 + 216 * X ^ 16 + 126 * X ^ 17 + 11 * X ^ 18 + 232 * X ^ 19) basisPow9 (by
    dsimp only [f, basisPow8, r1, basisPow9]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow10 : (ZMod 239)[X] :=
  54 + 228 * X + 233 * X ^ 2 + 210 * X ^ 3 + 76 * X ^ 4 + 83 * X ^ 5 + 56 * X ^ 6 + 213 * X ^ 7 + 38 * X ^ 8 + 68 * X ^ 9 + 22 * X ^ 10 + 156 * X ^ 11 + 214 * X ^ 12 + 122 * X ^ 13 + 105 * X ^ 14 + 29 * X ^ 15 + 72 * X ^ 16 + 232 * X ^ 17 + 118 * X ^ 18 + 131 * X ^ 19 + 52 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow10 : (AdjoinRoot.mk f r1) ^ 10 = AdjoinRoot.mk f basisPow10 := by
  rw [show (10 : ℕ) = 9 + 1 by decide, pow_add, pow_one, mk_basisPow9]
  exact mul_residue f basisPow9 r1 (134 + 165 * X + 79 * X ^ 2 + 208 * X ^ 3 + 66 * X ^ 4 + 212 * X ^ 5 + 25 * X ^ 6 + 18 * X ^ 7 + 58 * X ^ 8 + 129 * X ^ 9 + 4 * X ^ 10 + 181 * X ^ 11 + 59 * X ^ 12 + 154 * X ^ 13 + 12 * X ^ 14 + 22 * X ^ 15 + 91 * X ^ 16 + 96 * X ^ 17 + 13 * X ^ 18 + 48 * X ^ 19) basisPow10 (by
    dsimp only [f, basisPow9, r1, basisPow10]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow11 : (ZMod 239)[X] :=
  233 + 38 * X + 215 * X ^ 2 + 23 * X ^ 3 + 165 * X ^ 4 + 175 * X ^ 6 + 121 * X ^ 7 + 134 * X ^ 8 + 163 * X ^ 9 + 205 * X ^ 10 + 93 * X ^ 11 + 50 * X ^ 12 + 200 * X ^ 13 + 192 * X ^ 14 + 197 * X ^ 15 + 171 * X ^ 16 + 114 * X ^ 17 + 55 * X ^ 18 + 162 * X ^ 19 + 110 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow11 : (AdjoinRoot.mk f r1) ^ 11 = AdjoinRoot.mk f basisPow11 := by
  rw [show (11 : ℕ) = 10 + 1 by decide, pow_add, pow_one, mk_basisPow10]
  exact mul_residue f basisPow10 r1 (167 + 165 * X + 21 * X ^ 2 + 203 * X ^ 3 + 26 * X ^ 4 + 46 * X ^ 5 + 98 * X ^ 6 + 188 * X ^ 7 + 217 * X ^ 8 + 22 * X ^ 9 + 115 * X ^ 10 + 50 * X ^ 11 + 88 * X ^ 12 + 27 * X ^ 13 + 226 * X ^ 14 + 113 * X ^ 15 + 199 * X ^ 16 + 193 * X ^ 17 + 128 * X ^ 18 + 238 * X ^ 19) basisPow11 (by
    dsimp only [f, basisPow10, r1, basisPow11]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow12 : (ZMod 239)[X] :=
  27 + 21 * X + 196 * X ^ 2 + 33 * X ^ 4 + 210 * X ^ 5 + 53 * X ^ 6 + 175 * X ^ 7 + 157 * X ^ 8 + 223 * X ^ 9 + 228 * X ^ 10 + 188 * X ^ 11 + 16 * X ^ 12 + 238 * X ^ 13 + 194 * X ^ 14 + 55 * X ^ 15 + 110 * X ^ 16 + 69 * X ^ 17 + 55 * X ^ 18 + 117 * X ^ 19 + 70 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow12 : (AdjoinRoot.mk f r1) ^ 12 = AdjoinRoot.mk f basisPow12 := by
  rw [show (12 : ℕ) = 11 + 1 by decide, pow_add, pow_one, mk_basisPow11]
  exact mul_residue f basisPow11 r1 (190 + 198 * X + 152 * X ^ 2 + 41 * X ^ 3 + 33 * X ^ 4 + 45 * X ^ 5 + 122 * X ^ 6 + 136 * X ^ 7 + 189 * X ^ 8 + 19 * X ^ 9 + 206 * X ^ 10 + 124 * X ^ 11 + 82 * X ^ 12 + 4 * X ^ 13 + 53 * X ^ 14 + 130 * X ^ 15 + 217 * X ^ 16 + 178 * X ^ 17 + 78 * X ^ 18 + 99 * X ^ 19) basisPow12 (by
    dsimp only [f, basisPow11, r1, basisPow12]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow13 : (ZMod 239)[X] :=
  206 + 179 * X + 136 * X ^ 3 + 44 * X ^ 4 + 235 * X ^ 5 + 186 * X ^ 6 + 104 * X ^ 7 + 237 * X ^ 8 + 28 * X ^ 9 + 167 * X ^ 10 + 221 * X ^ 11 + 88 * X ^ 12 + 198 * X ^ 13 + 40 * X ^ 14 + 41 * X ^ 15 + 173 * X ^ 16 + 216 * X ^ 17 + 181 * X ^ 18 + 119 * X ^ 19 + 9 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow13 : (AdjoinRoot.mk f r1) ^ 13 = AdjoinRoot.mk f basisPow13 := by
  rw [show (13 : ℕ) = 12 + 1 by decide, pow_add, pow_one, mk_basisPow12]
  exact mul_residue f basisPow12 r1 (156 + X + 224 * X ^ 2 + 219 * X ^ 3 + 4 * X ^ 4 + 147 * X ^ 5 + 25 * X ^ 6 + 41 * X ^ 7 + 203 * X ^ 8 + 101 * X ^ 9 + 10 * X ^ 10 + 141 * X ^ 11 + 180 * X ^ 12 + 147 * X ^ 13 + 140 * X ^ 14 + 127 * X ^ 15 + 165 * X ^ 16 + 188 * X ^ 17 + 186 * X ^ 18 + 63 * X ^ 19) basisPow13 (by
    dsimp only [f, basisPow12, r1, basisPow13]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow14 : (ZMod 239)[X] :=
  7 + 193 * X + 231 * X ^ 2 + 30 * X ^ 3 + 208 * X ^ 4 + 21 * X ^ 5 + 178 * X ^ 6 + 27 * X ^ 7 + 89 * X ^ 8 + 124 * X ^ 9 + 25 * X ^ 10 + 51 * X ^ 11 + 129 * X ^ 12 + 24 * X ^ 13 + 76 * X ^ 14 + 186 * X ^ 15 + 8 * X ^ 16 + 84 * X ^ 17 + 237 * X ^ 18 + 189 * X ^ 19 + 51 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow14 : (AdjoinRoot.mk f r1) ^ 14 = AdjoinRoot.mk f basisPow14 := by
  rw [show (14 : ℕ) = 13 + 1 by decide, pow_add, pow_one, mk_basisPow13]
  exact mul_residue f basisPow13 r1 (182 + 155 * X + 191 * X ^ 2 + 21 * X ^ 3 + 52 * X ^ 4 + 237 * X ^ 5 + 171 * X ^ 6 + 105 * X ^ 7 + 77 * X ^ 8 + 211 * X ^ 9 + 20 * X ^ 10 + 68 * X ^ 11 + 101 * X ^ 12 + 171 * X ^ 13 + 115 * X ^ 14 + 118 * X ^ 15 + 38 * X ^ 16 + 193 * X ^ 17 + 238 * X ^ 18 + 32 * X ^ 19) basisPow14 (by
    dsimp only [f, basisPow13, r1, basisPow14]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow15 : (ZMod 239)[X] :=
  154 + 202 * X + 180 * X ^ 2 + 20 * X ^ 3 + 84 * X ^ 4 + 235 * X ^ 6 + 182 * X ^ 7 + 201 * X ^ 8 + 216 * X ^ 9 + 15 * X ^ 10 + 29 * X ^ 11 + 117 * X ^ 12 + 44 * X ^ 13 + 168 * X ^ 14 + 32 * X ^ 15 + 178 * X ^ 16 + 140 * X ^ 17 + 197 * X ^ 18 + 8 * X ^ 19 + 19 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow15 : (AdjoinRoot.mk f r1) ^ 15 = AdjoinRoot.mk f basisPow15 := by
  rw [show (15 : ℕ) = 14 + 1 by decide, pow_add, pow_one, mk_basisPow14]
  exact mul_residue f basisPow14 r1 (57 + 120 * X + 192 * X ^ 2 + 79 * X ^ 3 + 31 * X ^ 4 + 157 * X ^ 5 + 43 * X ^ 6 + 219 * X ^ 7 + 150 * X ^ 8 + 66 * X ^ 9 + 192 * X ^ 10 + 192 * X ^ 11 + 168 * X ^ 12 + 143 * X ^ 13 + 72 * X ^ 14 + 170 * X ^ 15 + 108 * X ^ 16 + 194 * X ^ 17 + 163 * X ^ 18 + 22 * X ^ 19) basisPow15 (by
    dsimp only [f, basisPow14, r1, basisPow15]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow16 : (ZMod 239)[X] :=
  108 + 68 * X + 102 * X ^ 2 + 115 * X ^ 3 + 41 * X ^ 4 + 102 * X ^ 5 + 199 * X ^ 6 + 101 * X ^ 7 + 192 * X ^ 8 + 164 * X ^ 9 + 175 * X ^ 10 + 98 * X ^ 11 + 108 * X ^ 12 + 62 * X ^ 13 + 163 * X ^ 14 + 124 * X ^ 15 + 145 * X ^ 16 + 67 * X ^ 17 + 178 * X ^ 18 + 210 * X ^ 19 + 236 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow16 : (AdjoinRoot.mk f r1) ^ 16 = AdjoinRoot.mk f basisPow16 := by
  rw [show (16 : ℕ) = 15 + 1 by decide, pow_add, pow_one, mk_basisPow15]
  exact mul_residue f basisPow15 r1 (19 + 53 * X + 127 * X ^ 2 + 161 * X ^ 3 + 69 * X ^ 4 + 229 * X ^ 5 + 134 * X ^ 6 + 109 * X ^ 7 + 55 * X ^ 8 + 120 * X ^ 9 + 159 * X ^ 10 + 47 * X ^ 11 + 105 * X ^ 12 + 148 * X ^ 13 + 94 * X ^ 14 + 157 * X ^ 15 + 200 * X ^ 16 + 62 * X ^ 17 + 95 * X ^ 18 + 41 * X ^ 19) basisPow16 (by
    dsimp only [f, basisPow15, r1, basisPow16]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow17 : (ZMod 239)[X] :=
  192 + 236 * X + 100 * X ^ 2 + 106 * X ^ 3 + 41 * X ^ 4 + 39 * X ^ 5 + 221 * X ^ 6 + 112 * X ^ 7 + 184 * X ^ 8 + 162 * X ^ 9 + 208 * X ^ 10 + 228 * X ^ 11 + 66 * X ^ 12 + 83 * X ^ 13 + 133 * X ^ 14 + 148 * X ^ 15 + 191 * X ^ 16 + 180 * X ^ 17 + 71 * X ^ 18 + 155 * X ^ 19 + 208 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow17 : (AdjoinRoot.mk f r1) ^ 17 = AdjoinRoot.mk f basisPow17 := by
  rw [show (17 : ℕ) = 16 + 1 by decide, pow_add, pow_one, mk_basisPow16]
  exact mul_residue f basisPow16 r1 (80 + 102 * X + 154 * X ^ 2 + 70 * X ^ 3 + 206 * X ^ 4 + 94 * X ^ 5 + 212 * X ^ 6 + 166 * X ^ 7 + 129 * X ^ 8 + 181 * X ^ 9 + 24 * X ^ 10 + 136 * X ^ 11 + 97 * X ^ 12 + 130 * X ^ 13 + 165 * X ^ 14 + 204 * X ^ 15 + 107 * X ^ 16 + 7 * X ^ 17 + 233 * X ^ 18 + 69 * X ^ 19) basisPow17 (by
    dsimp only [f, basisPow16, r1, basisPow17]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow18 : (ZMod 239)[X] :=
  233 + 136 * X + 30 * X ^ 2 + 147 * X ^ 3 + 200 * X ^ 4 + 132 * X ^ 5 + 97 * X ^ 6 + 114 * X ^ 7 + 178 * X ^ 8 + 184 * X ^ 9 + 220 * X ^ 10 + 157 * X ^ 11 + 99 * X ^ 12 + 204 * X ^ 13 + 81 * X ^ 14 + 41 * X ^ 15 + 39 * X ^ 16 + 73 * X ^ 17 + 194 * X ^ 18 + 136 * X ^ 19 + 51 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow18 : (AdjoinRoot.mk f r1) ^ 18 = AdjoinRoot.mk f basisPow18 := by
  rw [show (18 : ℕ) = 17 + 1 by decide, pow_add, pow_one, mk_basisPow17]
  exact mul_residue f basisPow17 r1 (92 + 43 * X + 21 * X ^ 2 + 47 * X ^ 3 + 9 * X ^ 4 + 107 * X ^ 5 + 17 * X ^ 6 + 71 * X ^ 7 + 107 * X ^ 8 + 129 * X ^ 9 + 86 * X ^ 10 + 48 * X ^ 11 + 49 * X ^ 12 + 129 * X ^ 13 + 199 * X ^ 14 + 61 * X ^ 15 + 219 * X ^ 16 + 111 * X ^ 17 + 156 * X ^ 18 + 235 * X ^ 19) basisPow18 (by
    dsimp only [f, basisPow17, r1, basisPow18]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow19 : (ZMod 239)[X] :=
  120 + 50 * X + 8 * X ^ 2 + 212 * X ^ 3 + 176 * X ^ 4 + 58 * X ^ 5 + 195 * X ^ 6 + 231 * X ^ 7 + 136 * X ^ 8 + 20 * X ^ 9 + 28 * X ^ 10 + 40 * X ^ 11 + 57 * X ^ 12 + 213 * X ^ 13 + 50 * X ^ 14 + 14 * X ^ 15 + 33 * X ^ 16 + 149 * X ^ 17 + 152 * X ^ 18 + 130 * X ^ 19 + 162 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow19 : (AdjoinRoot.mk f r1) ^ 19 = AdjoinRoot.mk f basisPow19 := by
  rw [show (19 : ℕ) = 18 + 1 by decide, pow_add, pow_one, mk_basisPow18]
  exact mul_residue f basisPow18 r1 (25 + 7 * X + 73 * X ^ 3 + 138 * X ^ 4 + 62 * X ^ 5 + 67 * X ^ 6 + 95 * X ^ 7 + 171 * X ^ 8 + 125 * X ^ 9 + 8 * X ^ 10 + 200 * X ^ 11 + 14 * X ^ 12 + 26 * X ^ 13 + 197 * X ^ 14 + 53 * X ^ 15 + 230 * X ^ 16 + 128 * X ^ 17 + 187 * X ^ 18 + 22 * X ^ 19) basisPow19 (by
    dsimp only [f, basisPow18, r1, basisPow19]
    ring_nf <;> reduce_mod_char <;> ring)

private noncomputable def basisPow20 : (ZMod 239)[X] :=
  113 + 125 * X + 190 * X ^ 2 + 161 * X ^ 3 + 38 * X ^ 4 + 107 * X ^ 5 + 75 * X ^ 6 + 74 * X ^ 7 + 188 * X ^ 8 + 63 * X ^ 9 + 35 * X ^ 10 + 17 * X ^ 11 + 133 * X ^ 12 + 11 * X ^ 13 + 181 * X ^ 14 + 177 * X ^ 15 + 229 * X ^ 16 + 15 * X ^ 17 + 67 * X ^ 18 + 233 * X ^ 19 + 98 * X ^ 20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem mk_basisPow20 : (AdjoinRoot.mk f r1) ^ 20 = AdjoinRoot.mk f basisPow20 := by
  rw [show (20 : ℕ) = 19 + 1 by decide, pow_add, pow_one, mk_basisPow19]
  exact mul_residue f basisPow19 r1 (99 + 97 * X + 167 * X ^ 2 + 191 * X ^ 3 + 62 * X ^ 4 + 213 * X ^ 5 + 15 * X ^ 6 + 22 * X ^ 7 + 34 * X ^ 8 + 105 * X ^ 9 + 75 * X ^ 10 + 72 * X ^ 11 + 22 * X ^ 12 + 74 * X ^ 13 + 57 * X ^ 14 + 173 * X ^ 15 + 37 * X ^ 16 + 58 * X ^ 17 + 131 * X ^ 18 + 98 * X ^ 19) basisPow20 (by
    dsimp only [f, basisPow19, r1, basisPow20]
    ring_nf <;> reduce_mod_char <;> ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step2 : (AdjoinRoot.mk f r1) ^ 239 = AdjoinRoot.mk f r2 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r1 = AdjoinRoot.mk f (3 + 224 * r1 + 57 * basisPow2 + 96 * basisPow3 + 91 * basisPow4 + 218 * basisPow5 + 154 * basisPow6 + 22 * basisPow7 + 71 * basisPow8 + 208 * basisPow9 + 45 * basisPow10 + 59 * basisPow11 + 72 * basisPow12 + 46 * basisPow13 + 188 * basisPow14 + 94 * basisPow15 + 86 * basisPow16 + 200 * basisPow17 + 142 * basisPow18 + 94 * basisPow19 + 216 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (3 + 224 * X + 57 * X ^ 2 + 96 * X ^ 3 + 91 * X ^ 4 + 218 * X ^ 5 + 154 * X ^ 6 + 22 * X ^ 7 + 71 * X ^ 8 + 208 * X ^ 9 + 45 * X ^ 10 + 59 * X ^ 11 + 72 * X ^ 12 + 46 * X ^ 13 + 188 * X ^ 14 + 94 * X ^ 15 + 86 * X ^ 16 + 200 * X ^ 17 + 142 * X ^ 18 + 94 * X ^ 19 + 216 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow17, basisPow18, basisPow19, basisPow20, r2]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob2 : AdjoinRoot.mk f (X ^ (239 ^ 2)) = AdjoinRoot.mk f r2 := by
  exact frobenius_succ (k := 1) frob1 step2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step3 : (AdjoinRoot.mk f r2) ^ 239 = AdjoinRoot.mk f r3 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r2 = AdjoinRoot.mk f (217 + 121 * r1 + 14 * basisPow2 + 237 * basisPow3 + 2 * basisPow4 + 25 * basisPow5 + 200 * basisPow6 + 173 * basisPow7 + 8 * basisPow8 + 43 * basisPow9 + 195 * basisPow10 + 129 * basisPow11 + 2 * basisPow12 + 159 * basisPow13 + 85 * basisPow14 + 8 * basisPow15 + 196 * basisPow16 + 122 * basisPow17 + 94 * basisPow18 + 100 * basisPow19 + 176 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (217 + 121 * X + 14 * X ^ 2 + 237 * X ^ 3 + 2 * X ^ 4 + 25 * X ^ 5 + 200 * X ^ 6 + 173 * X ^ 7 + 8 * X ^ 8 + 43 * X ^ 9 + 195 * X ^ 10 + 129 * X ^ 11 + 2 * X ^ 12 + 159 * X ^ 13 + 85 * X ^ 14 + 8 * X ^ 15 + 196 * X ^ 16 + 122 * X ^ 17 + 94 * X ^ 18 + 100 * X ^ 19 + 176 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow17, basisPow18, basisPow19, basisPow20, r3]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob3 : AdjoinRoot.mk f (X ^ (239 ^ 3)) = AdjoinRoot.mk f r3 := by
  exact frobenius_succ (k := 2) frob2 step3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step4 : (AdjoinRoot.mk f r3) ^ 239 = AdjoinRoot.mk f r4 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r3 = AdjoinRoot.mk f (99 + 10 * r1 + 42 * basisPow2 + 173 * basisPow3 + 189 * basisPow4 + 56 * basisPow5 + 55 * basisPow6 + 121 * basisPow7 + 119 * basisPow8 + 96 * basisPow9 + 227 * basisPow10 + 101 * basisPow11 + 184 * basisPow12 + 199 * basisPow13 + 225 * basisPow14 + 49 * basisPow15 + 68 * basisPow16 + 96 * basisPow17 + 52 * basisPow18 + 184 * basisPow19 + 114 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (99 + 10 * X + 42 * X ^ 2 + 173 * X ^ 3 + 189 * X ^ 4 + 56 * X ^ 5 + 55 * X ^ 6 + 121 * X ^ 7 + 119 * X ^ 8 + 96 * X ^ 9 + 227 * X ^ 10 + 101 * X ^ 11 + 184 * X ^ 12 + 199 * X ^ 13 + 225 * X ^ 14 + 49 * X ^ 15 + 68 * X ^ 16 + 96 * X ^ 17 + 52 * X ^ 18 + 184 * X ^ 19 + 114 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow17, basisPow18, basisPow19, basisPow20, r4]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob4 : AdjoinRoot.mk f (X ^ (239 ^ 4)) = AdjoinRoot.mk f r4 := by
  exact frobenius_succ (k := 3) frob3 step4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step5 : (AdjoinRoot.mk f r4) ^ 239 = AdjoinRoot.mk f r5 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r4 = AdjoinRoot.mk f (158 + 216 * r1 + 177 * basisPow2 + 165 * basisPow3 + 78 * basisPow4 + 73 * basisPow5 + 228 * basisPow6 + 106 * basisPow7 + 195 * basisPow8 + 104 * basisPow9 + 144 * basisPow10 + 112 * basisPow11 + 90 * basisPow12 + 49 * basisPow13 + 60 * basisPow14 + 186 * basisPow15 + 212 * basisPow16 + 78 * basisPow17 + 12 * basisPow18 + 142 * basisPow19 + 170 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (158 + 216 * X + 177 * X ^ 2 + 165 * X ^ 3 + 78 * X ^ 4 + 73 * X ^ 5 + 228 * X ^ 6 + 106 * X ^ 7 + 195 * X ^ 8 + 104 * X ^ 9 + 144 * X ^ 10 + 112 * X ^ 11 + 90 * X ^ 12 + 49 * X ^ 13 + 60 * X ^ 14 + 186 * X ^ 15 + 212 * X ^ 16 + 78 * X ^ 17 + 12 * X ^ 18 + 142 * X ^ 19 + 170 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow17, basisPow18, basisPow19, basisPow20, r5]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob5 : AdjoinRoot.mk f (X ^ (239 ^ 5)) = AdjoinRoot.mk f r5 := by
  exact frobenius_succ (k := 4) frob4 step5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step6 : (AdjoinRoot.mk f r5) ^ 239 = AdjoinRoot.mk f r6 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r5 = AdjoinRoot.mk f (95 + 108 * r1 + 147 * basisPow2 + 190 * basisPow3 + 194 * basisPow4 + 17 * basisPow5 + 141 * basisPow6 + 85 * basisPow7 + 190 * basisPow8 + 60 * basisPow9 + 202 * basisPow10 + 128 * basisPow11 + 125 * basisPow12 + 211 * basisPow13 + 70 * basisPow14 + 118 * basisPow15 + 56 * basisPow16 + 207 * basisPow17 + 195 * basisPow18 + 132 * basisPow19 + 183 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (95 + 108 * X + 147 * X ^ 2 + 190 * X ^ 3 + 194 * X ^ 4 + 17 * X ^ 5 + 141 * X ^ 6 + 85 * X ^ 7 + 190 * X ^ 8 + 60 * X ^ 9 + 202 * X ^ 10 + 128 * X ^ 11 + 125 * X ^ 12 + 211 * X ^ 13 + 70 * X ^ 14 + 118 * X ^ 15 + 56 * X ^ 16 + 207 * X ^ 17 + 195 * X ^ 18 + 132 * X ^ 19 + 183 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow17, basisPow18, basisPow19, basisPow20, r6]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob6 : AdjoinRoot.mk f (X ^ (239 ^ 6)) = AdjoinRoot.mk f r6 := by
  exact frobenius_succ (k := 5) frob5 step6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step7 : (AdjoinRoot.mk f r6) ^ 239 = AdjoinRoot.mk f r7 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r6 = AdjoinRoot.mk f (202 + 22 * r1 + 56 * basisPow2 + 236 * basisPow3 + 79 * basisPow4 + 100 * basisPow5 + 159 * basisPow6 + 22 * basisPow7 + 177 * basisPow8 + 158 * basisPow9 + 82 * basisPow10 + 231 * basisPow11 + 39 * basisPow12 + 24 * basisPow13 + 230 * basisPow14 + 96 * basisPow15 + 96 * basisPow16 + 206 * basisPow18 + 162 * basisPow19 + 22 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (202 + 22 * X + 56 * X ^ 2 + 236 * X ^ 3 + 79 * X ^ 4 + 100 * X ^ 5 + 159 * X ^ 6 + 22 * X ^ 7 + 177 * X ^ 8 + 158 * X ^ 9 + 82 * X ^ 10 + 231 * X ^ 11 + 39 * X ^ 12 + 24 * X ^ 13 + 230 * X ^ 14 + 96 * X ^ 15 + 96 * X ^ 16 + 206 * X ^ 18 + 162 * X ^ 19 + 22 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow18, basisPow19, basisPow20, r7]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob7 : AdjoinRoot.mk f (X ^ (239 ^ 7)) = AdjoinRoot.mk f r7 := by
  exact frobenius_succ (k := 6) frob6 step7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step8 : (AdjoinRoot.mk f r7) ^ 239 = AdjoinRoot.mk f r8 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r7 = AdjoinRoot.mk f (191 + 61 * r1 + 112 * basisPow2 + 205 * basisPow3 + 47 * basisPow4 + 95 * basisPow5 + 47 * basisPow6 + 201 * basisPow7 + 116 * basisPow8 + 225 * basisPow9 + 116 * basisPow10 + 84 * basisPow11 + 105 * basisPow12 + 39 * basisPow13 + 46 * basisPow14 + 69 * basisPow15 + 91 * basisPow16 + 111 * basisPow17 + 97 * basisPow18 + 203 * basisPow19) := by
    change aeval (AdjoinRoot.mk f r1) (191 + 61 * X + 112 * X ^ 2 + 205 * X ^ 3 + 47 * X ^ 4 + 95 * X ^ 5 + 47 * X ^ 6 + 201 * X ^ 7 + 116 * X ^ 8 + 225 * X ^ 9 + 116 * X ^ 10 + 84 * X ^ 11 + 105 * X ^ 12 + 39 * X ^ 13 + 46 * X ^ 14 + 69 * X ^ 15 + 91 * X ^ 16 + 111 * X ^ 17 + 97 * X ^ 18 + 203 * X ^ 19) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow17, basisPow18, basisPow19, r8]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob8 : AdjoinRoot.mk f (X ^ (239 ^ 8)) = AdjoinRoot.mk f r8 := by
  exact frobenius_succ (k := 7) frob7 step8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step9 : (AdjoinRoot.mk f r8) ^ 239 = AdjoinRoot.mk f r9 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r8 = AdjoinRoot.mk f (152 + 118 * r1 + 228 * basisPow2 + 115 * basisPow3 + 170 * basisPow4 + 79 * basisPow5 + 202 * basisPow6 + 39 * basisPow7 + 76 * basisPow8 + 229 * basisPow9 + 198 * basisPow10 + 143 * basisPow11 + 89 * basisPow12 + 162 * basisPow13 + 149 * basisPow14 + 74 * basisPow15 + 31 * basisPow16 + 130 * basisPow17 + 118 * basisPow18 + 139 * basisPow19 + 169 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (152 + 118 * X + 228 * X ^ 2 + 115 * X ^ 3 + 170 * X ^ 4 + 79 * X ^ 5 + 202 * X ^ 6 + 39 * X ^ 7 + 76 * X ^ 8 + 229 * X ^ 9 + 198 * X ^ 10 + 143 * X ^ 11 + 89 * X ^ 12 + 162 * X ^ 13 + 149 * X ^ 14 + 74 * X ^ 15 + 31 * X ^ 16 + 130 * X ^ 17 + 118 * X ^ 18 + 139 * X ^ 19 + 169 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow17, basisPow18, basisPow19, basisPow20, r9]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob9 : AdjoinRoot.mk f (X ^ (239 ^ 9)) = AdjoinRoot.mk f r9 := by
  exact frobenius_succ (k := 8) frob8 step9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
private theorem step10 : (AdjoinRoot.mk f r9) ^ 239 = AdjoinRoot.mk f r10 := by
  rw [frobenius_transport frob1]
  have hEval : aeval (AdjoinRoot.mk f r1) r9 = AdjoinRoot.mk f (147 + 104 * r1 + 112 * basisPow2 + 114 * basisPow3 + 138 * basisPow4 + 154 * basisPow5 + 203 * basisPow6 + 235 * basisPow7 + 114 * basisPow8 + 94 * basisPow9 + 94 * basisPow10 + 154 * basisPow11 + 146 * basisPow12 + 171 * basisPow13 + 168 * basisPow14 + 124 * basisPow15 + 134 * basisPow16 + 154 * basisPow17 + 5 * basisPow18 + 6 * basisPow19 + 111 * basisPow20) := by
    change aeval (AdjoinRoot.mk f r1) (147 + 104 * X + 112 * X ^ 2 + 114 * X ^ 3 + 138 * X ^ 4 + 154 * X ^ 5 + 203 * X ^ 6 + 235 * X ^ 7 + 114 * X ^ 8 + 94 * X ^ 9 + 94 * X ^ 10 + 154 * X ^ 11 + 146 * X ^ 12 + 171 * X ^ 13 + 168 * X ^ 14 + 124 * X ^ 15 + 134 * X ^ 16 + 154 * X ^ 17 + 5 * X ^ 18 + 6 * X ^ 19 + 111 * X ^ 20) = _
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X, mk_basisPow2, mk_basisPow3, mk_basisPow4, mk_basisPow5, mk_basisPow6, mk_basisPow7, mk_basisPow8, mk_basisPow9, mk_basisPow10, mk_basisPow11, mk_basisPow12, mk_basisPow13, mk_basisPow14, mk_basisPow15, mk_basisPow16, mk_basisPow17, mk_basisPow18, mk_basisPow19, mk_basisPow20]
  rw [hEval]
  congr 1
  dsimp only [r1, basisPow2, basisPow3, basisPow4, basisPow5, basisPow6, basisPow7, basisPow8, basisPow9, basisPow10, basisPow11, basisPow12, basisPow13, basisPow14, basisPow15, basisPow16, basisPow17, basisPow18, basisPow19, basisPow20, r10]
  ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob10 : AdjoinRoot.mk f (X ^ (239 ^ 10)) = AdjoinRoot.mk f r10 := by
  exact frobenius_succ (k := 9) frob9 step10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem frob_coprime10 : IsCoprime f (X ^ (239 ^ 10) - X) := by
  refine coprime_of_remainder (r := r10 - X) ?_ ?_
  · simp only [map_sub, frob10]
  · refine ⟨146 + 189 * X + 178 * X ^ 2 + 164 * X ^ 3 + 130 * X ^ 4 + 63 * X ^ 5 + 166 * X ^ 6 + 129 * X ^ 7 + 154 * X ^ 8 + 52 * X ^ 9 + 195 * X ^ 10 + 23 * X ^ 11 + 141 * X ^ 12 + 74 * X ^ 13 + 217 * X ^ 14 + 145 * X ^ 15 + 186 * X ^ 16 + 202 * X ^ 17 + 127 * X ^ 18 + 74 * X ^ 19, 177 + 214 * X + 81 * X ^ 2 + 230 * X ^ 3 + 115 * X ^ 4 + 89 * X ^ 5 + 87 * X ^ 6 + 173 * X ^ 7 + 160 * X ^ 8 + 58 * X ^ 9 + 228 * X ^ 10 + 147 * X ^ 11 + 210 * X ^ 12 + 60 * X ^ 13 + 167 * X ^ 14 + 72 * X ^ 15 + 102 * X ^ 16 + 144 * X ^ 17 + 86 * X ^ 18 + 180 * X ^ 19 + 112 * X ^ 20, ?_⟩
    dsimp only [f, r10]
    ring_nf <;> reduce_mod_char <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_degree : f.natDegree = 21 := by
  unfold f
  compute_degree!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem cert_monic : f.Monic := by
  unfold f
  monicity!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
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
set_option maxHeartbeats 6000000 in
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
set_option maxHeartbeats 6000000 in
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
