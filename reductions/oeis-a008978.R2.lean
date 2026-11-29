import OMAStatements.S_oeis_a008978

/-
Copyright (c) 2026 Seiichi Manyama. All rights reserved.
Released under Apache 2.0 license.
Lagrange–Bürmann lemmas adapted from Seiichi Manyama, commit 21d5273c20a3771ded85855b0f429fdc76c1b080.
https://github.com/manman4/mathlib4/blob/21d5273c20a3771ded85855b0f429fdc76c1b080/Mathlib/RingTheory/PowerSeries/LagrangeInversion.lean
-/

namespace PowerSeries


open Finset

section CommRing

variable {R : Type*} [CommRing R]
variable {P Y : R⟦X⟧}

private lemma bala_constantCoeff_eq_zero (hY : Y = X * P.subst Y) : Y.constantCoeff = 0 := by
  simpa using congrArg constantCoeff hY

private lemma bala_hasSubst_of_fixedPoint (hY : Y = X * P.subst Y) : HasSubst Y :=
  HasSubst.of_constantCoeff_zero' (bala_constantCoeff_eq_zero hY)

end CommRing


private theorem bala_coeff_subst {R : Type*} [CommRing R] {P Y : PowerSeries R}
    (hY : Y = X * P.subst Y) (f : PowerSeries R) (n : ℕ) :
    coeff n (f.subst Y) = ∑ d ∈ range (n + 1), coeff d f * coeff n (Y ^ d) := by
  rw [coeff_subst' (bala_hasSubst_of_fixedPoint hY)]
  rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · simp only [smul_eq_mul]
  · intro d hd
    by_contra hn
    have hzero : coeff n (Y ^ d) = 0 := by
      nth_rw 1 [hY]
      rw [mul_pow, coeff_X_pow_mul', if_neg (by simpa using hn)]
    exact hd (by simp [hzero])

private theorem bala_coeff_derivative_mul {R : Type*} [CommRing R] (f g : PowerSeries R)
    (n : ℕ) :
    coeff n (derivative R f * g) =
      ∑ d ∈ range (n + 2), coeff d f * (d • coeff (n + 1 - d) g) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j =>
    coeff i (derivative R f) * coeff j g)]
  conv_rhs => rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ']
  simp only [zero_nsmul, mul_zero, add_zero]
  refine sum_congr rfl fun d hd => ?_
  simp [coeff_derivative, nsmul_eq_mul, mul_left_comm, mul_comm]

section TorsionFree

variable {R : Type*} [CommRing R] [IsAddTorsionFree R]
variable {P Y : R⟦X⟧}
variable (hY : Y = X * P.subst Y)
include hY

private theorem bala_lagrange_inversion_coeff_pow_of_le {m k : ℕ} (hk : k ≤ m + 1) :
    (m + 1) • (Y ^ k).coeff (m + 1) = k • (P ^ (m + 1)).coeff (m + 1 - k) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    obtain ⟨t, hmt⟩ := Nat.exists_eq_add_of_le hk
    have hcoe : (Y ^ k).coeff (m + 1) = coeff t ((P ^ k).subst Y) := by
      nth_rw 1 [hmt, hY, mul_pow, ← subst_pow (bala_hasSubst_of_fixedPoint hY), add_comm k t,
        coeff_X_pow_mul]
    rcases t with _ | t
    · rw [hcoe, bala_coeff_subst hY, hmt]
      simp
    have hih : ∀ l ∈ range (t + 2), (t + 1) • ((P ^ k).coeff l * (Y ^ l).coeff (t + 1)) =
        (P ^ k).coeff l * (l • (P ^ (t + 1)).coeff (t + 1 - l)) := by
      intro l hl
      rw [← mul_smul_comm, ih t (by omega) (mem_range_succ_iff.mp hl)]
    have hpoly : (k + t + 1) • (d⁄dX R (P ^ k) * P ^ (t + 1)) = k • d⁄dX R (P ^ (k + (t + 1))) := by
      rw [derivative_pow, derivative_pow, Nat.sub_add_comm hk0, pow_add]
      push_cast
      ring
    have hcoeff : (k + t + 1) • (d⁄dX R (P ^ k) * P ^ (t + 1)).coeff t =
        k • (t + 1) • (P ^ (k + (t + 1))).coeff (t + 1) := by
      simpa only [map_nsmul, coeff_derivative, ← Nat.cast_add_one, ← nsmul_eq_mul'] using
        congrArg (coeff t) hpoly
    have hsum : (t + 1) • (Y ^ k).coeff (m + 1) = (d⁄dX R (P ^ k) * P ^ (t + 1)).coeff t := by
      rw [hcoe, bala_coeff_subst hY, smul_sum,
        bala_coeff_derivative_mul]
      exact sum_congr rfl hih
    apply nsmul_right_injective (Nat.succ_ne_zero t)
    simp [hmt] at *
    linear_combination (k + t + 1) • hsum + hcoeff
/-- Lagrange–Bürmann coefficient transfer, adapted from Manyama's formalization. -/
theorem bala_lagrange_burmann_coeff (n : ℕ) (H : R⟦X⟧) :
    (n + 1) • coeff (n + 1) (H.subst Y) = (d⁄dX R H * P ^ (n + 1)).coeff n := by
  rw [bala_coeff_subst hY, smul_sum, bala_coeff_derivative_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← mul_smul_comm, bala_lagrange_inversion_coeff_pow_of_le hY (mem_range_succ_iff.mp hi)]

end TorsionFree

end PowerSeries

namespace PowerSeries

theorem bala_exists_integral_inverse (EI : PowerSeries ℤ)
    (hEI : constantCoeff EI = 1) :
    ∃ YI : PowerSeries ℤ, YI.constantCoeff = 0 ∧
      (X * EI ^ 120).subst YI = X := by
  let W : PowerSeries ℤ := X * EI ^ 120
  have hW : W.constantCoeff = 0 := by simp [W]
  have hW1 : W.coeff 1 = 1 := by
    simpa [W, coeff_zero_eq_constantCoeff_apply, hEI] using coeff_X_pow_mul (EI ^ 120) 1 0
  have hWu : IsUnit (W.coeff 1) := hW1 ▸ isUnit_one
  exact ⟨W.substInvOfIsUnit hWu, constantCoeff_substInvOfIsUnit W hWu,
    subst_substInvOfIsUnit_right W hW hWu⟩

theorem bala_fixedPoint_of_subst (e : (PowerSeries ℚ)ˣ) {Y : PowerSeries ℚ}
    (hY0 : Y.constantCoeff = 0)
    (hY : (X * (↑e : PowerSeries ℚ) ^ 120).subst Y = X) :
    Y = X * (((↑e⁻¹ : PowerSeries ℚ) ^ 120).subst Y) := by
  have hYs := HasSubst.of_constantCoeff_zero' hY0
  rw [subst_mul hYs, subst_X hYs] at hY
  rw [← hY, mul_assoc, ← subst_mul hYs, ← mul_pow, Units.mul_inv, one_pow]
  rw [← coe_substAlgHom hYs, map_one, mul_one]

end PowerSeries

namespace PowerSeries

private theorem bala_derivative_zpow_units (e : (PowerSeries ℚ)ˣ) (k : ℤ) :
    derivative ℚ (↑(e ^ k) : PowerSeries ℚ) =
      (k : ℚ) • ((↑(e ^ (k - 1)) : PowerSeries ℚ) * derivative ℚ ↑e) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      rw [show ((Int.ofNat (n + 1)) - 1) = (n : ℤ) by simp [Int.ofNat_eq_natCast]]
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, derivative_pow,
        Nat.add_sub_cancel, Int.cast_natCast]
      rw [Algebra.smul_def]
      simp [mul_assoc]
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      show -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) by omega]
    simp only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, derivative_pow, derivative_inv, Nat.add_sub_cancel]
    rw [Algebra.smul_def, map_neg, map_natCast, pow_add]
    ring

end PowerSeries

namespace PowerSeries

private theorem bala_diag_substitution (e : (PowerSeries ℚ)ˣ)
    {Y : PowerSeries ℚ} (hY0 : Y.constantCoeff = 0)
    (hY : (X * (↑e : PowerSeries ℚ) ^ 120).subst Y = X)
    (n q : ℕ) :
    ((n + 1 : ℕ) : ℚ) * coeff (n + 1) (((↑e : PowerSeries ℚ).subst Y) ^ q) =
      (q : ℚ) * coeff n ((↑(e ^ ((q : ℤ) - 1 - 120 * (n + 1))) : PowerSeries ℚ) *
        derivative ℚ (↑e : PowerSeries ℚ)) := by
  have hYs := HasSubst.of_constantCoeff_zero' hY0
  let P : PowerSeries ℚ := ↑(e ^ (-120 : ℤ))
  have hf : Y = X * P.subst Y := by
    have hP : P = (↑e⁻¹ : PowerSeries ℚ) ^ 120 := by
      change (↑(e ^ (-((120 : ℕ) : ℤ))) : PowerSeries ℚ) = _
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hP]
    exact bala_fixedPoint_of_subst e hY0 hY
  have h := bala_lagrange_burmann_coeff hf n ((↑e : PowerSeries ℚ) ^ q)
  rw [subst_pow hYs] at h
  have hD := bala_derivative_zpow_units e (q : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast] at hD
  have hp : P ^ (n + 1) =
      (↑(e ^ (-120 * ((n + 1 : ℕ) : ℤ))) : PowerSeries ℚ) := by
    dsimp [P]
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [hD, hp, smul_mul_assoc, map_smul] at h
  simp only [smul_eq_mul, nsmul_eq_mul] at h
  convert h using 3
  rw [mul_right_comm, ← Units.val_mul, ← zpow_add]
  congr 3

private theorem bala_power_diff_factor (F G : PowerSeries ℚ)
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1) (q : ℕ) :
    ∃ S : PowerSeries ℚ, F ^ q - G ^ q = (F - G) * S ∧ S.constantCoeff = q := by
  induction q with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨S, hS, hS0⟩ := ih
    refine ⟨F * S + G ^ q, ?_, ?_⟩
    · rw [pow_succ', pow_succ']
      linear_combination F * hS
    · simp [hF, hG, hS0, Nat.cast_succ]

theorem bala_diagonal_unique {F G : PowerSeries ℚ}
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1)
    (hFG : ∀ n : ℕ, 0 < n → coeff n (F ^ (120 * n)) = coeff n (G ^ (120 * n))) :
    F = G := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [coeff_zero_eq_constantCoeff_apply] using hF.trans hG.symm
    have hd : X ^ n ∣ F - G := X_pow_dvd_iff.mpr fun i hi => by
      rw [map_sub, ih i hi, sub_self]
    obtain ⟨S, hS⟩ := hd
    obtain ⟨T, hT, hT0⟩ := bala_power_diff_factor F G hF hG (120 * n)
    have hc : ∀ W : PowerSeries ℚ, coeff n (X ^ n * W) = W.constantCoeff := by
      intro W
      simpa [coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul W n 0
    have hz : coeff n (F ^ (120 * n) - G ^ (120 * n)) = 0 := by
      rw [map_sub, hFG n (by omega), sub_self]
    rw [hT, hS, mul_assoc, hc, map_mul, hT0] at hz
    have hSq : S.constantCoeff = 0 := (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast
      (show 120 * n ≠ 0 by omega))
    apply sub_eq_zero.mp
    rw [← map_sub, hS, hc, hSq]

end PowerSeries

namespace PowerSeries

private theorem bala_map_subst_int (f y : PowerSeries ℤ) (hy : y.constantCoeff = 0) :
    map (Int.castRingHom ℚ) (f.subst y) =
      (map (Int.castRingHom ℚ) f).subst (map (Int.castRingHom ℚ) y) :=
  map_subst (HasSubst.of_constantCoeff_zero' hy) f

private theorem bala_constantCoeff_map_int (f : PowerSeries ℤ) :
    (map (Int.castRingHom ℚ) f).constantCoeff = (f.constantCoeff : ℚ) := rfl

theorem bala_inversion_transfer
    (b : ℕ → ℚ) (E F : PowerSeries ℚ) (e : (PowerSeries ℚ)ˣ)
    (he : (↑e : PowerSeries ℚ) = E)
    (hE : E.constantCoeff = 1)
    (hDE : X * derivative ℚ E = E * mk b)
    (hF : F.constantCoeff = 1)
    (hFd : ∀ n : ℕ, 0 < n → coeff n (F ^ (120 * n)) = (120 : ℚ) * b n)
    (hEI : ∃ EI : PowerSeries ℤ, EI.map (Int.castRingHom ℚ) = E) :
    (∃ FI : PowerSeries ℤ, FI.map (Int.castRingHom ℚ) = F) ∧
    (∀ r n : ℕ, 0 < n → ((r : ℚ) - 120) * coeff n (F ^ (r * n)) =
      (r : ℚ) * coeff n (↑(e ^ (((r : ℤ) - 120) * (n : ℤ))) : PowerSeries ℚ)) := by
  obtain ⟨EI, hEI⟩ := hEI
  have hEI' : EI.constantCoeff = 1 := by
    have ha : (↑EI.constantCoeff : ℚ) = 1 := by
      simpa [← hEI, bala_constantCoeff_map_int] using hE
    exact_mod_cast ha
  obtain ⟨YI, hYI0, hYIX⟩ := bala_exists_integral_inverse EI hEI'
  let Y := YI.map (Int.castRingHom ℚ)
  have hY0 : Y.constantCoeff = 0 := by simp [Y, bala_constantCoeff_map_int, hYI0]
  have hYX : (X * (↑e : PowerSeries ℚ) ^ 120).subst Y = X := by
    have hm := congrArg (map (Int.castRingHom ℚ)) hYIX
    rw [bala_map_subst_int _ _ hYI0] at hm
    simpa [Y, he, map_X, hEI] using hm
  let F0 : PowerSeries ℚ := E.subst Y
  have hF0 : F0.constantCoeff = 1 := by
    dsimp only [F0]
    rw [← coeff_zero_eq_constantCoeff_apply,
      bala_coeff_subst (bala_fixedPoint_of_subst e hY0 hYX), Finset.sum_range_one]
    simpa [coeff_zero_eq_constantCoeff_apply] using hE
  have hlog : X * ((↑e⁻¹ : PowerSeries ℚ) * derivative ℚ ↑e) = mk b := by
    calc
      _ = (↑e⁻¹ : PowerSeries ℚ) * (X * derivative ℚ ↑e) := by ring
      _ = mk b := by
        rw [he, hDE, ← he, ← mul_assoc, Units.inv_mul, one_mul]
  have hdiag0 : ∀ n : ℕ, 0 < n →
      coeff n (F0 ^ (120 * n)) = (120 : ℚ) * b n := by
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hc := bala_diag_substitution e hY0 hYX j (120 * (j + 1))
    have hx : ((120 * (j + 1) : ℕ) : ℤ) - 1 - 120 * (↑j + 1) = -1 := by
      push_cast
      ring
    rw [hx, zpow_neg_one, he] at hc
    have hl := congrArg (coeff (j + 1)) hlog
    have hX (U : PowerSeries ℚ) : coeff (j + 1) (X * U) = coeff j U := by
      simpa using coeff_X_pow_mul U 1 j
    rw [hX, coeff_mk, he] at hl
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℚ) ≠ 0)
    dsimp only [F0]
    rw [hc, hl, Nat.cast_mul]
    ring
  have hFF0 : F = F0 := bala_diagonal_unique hF hF0 (fun n hn => (hFd n hn).trans (hdiag0 n hn).symm)
  constructor
  · refine ⟨EI.subst YI, ?_⟩
    rw [bala_map_subst_int _ _ hYI0, hEI, hFF0]
  · intro r n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let s : ℤ := (r : ℤ) - 120
    have hc := bala_diag_substitution e hY0 hYX j (r * (j + 1))
    have hexp : ((r * (j + 1) : ℕ) : ℤ) - 1 - 120 * (↑j + 1) =
        s * ((j + 1 : ℕ) : ℤ) - 1 := by
      dsimp [s]
      push_cast
      ring
    rw [hexp, he] at hc
    have hd := congrArg (coeff j) (bala_derivative_zpow_units e (s * ((j + 1 : ℕ) : ℤ)))
    rw [coeff_derivative, map_smul, he] at hd
    rw [hFF0]
    change ((r : ℚ) - 120) * coeff (j + 1) (F0 ^ (r * (j + 1))) =
      (r : ℚ) * coeff (j + 1) (↑(e ^ (s * ((j + 1 : ℕ) : ℤ))) : PowerSeries ℚ)
    rw [← show (s : ℚ) = (r : ℚ) - 120 by simp [s]]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) : ((j + 1 : ℕ) : ℚ) ≠ 0)
    simp only [F0, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul, Int.cast_mul, Int.cast_add,
      Int.cast_one, Int.cast_natCast] at hc hd ⊢
    linear_combination (s : ℚ) * hc - (r : ℚ) * hd

end PowerSeries

namespace OMA.R_oeis_a008978_R2

open PowerSeries
open OMA.S_oeis_a008978 (a)
open scoped BigOperators

/-- Arithmetic inputs for the normalized five-part multinomial sequence.
The third clause states a relative congruence with a denominator prime to `p`.
The final clause records the truncated Legendre carry bound, including at `p = 5`. -/
def H1 : Prop :=
  let b : ℕ → ℚ := fun n => if n = 0 then 0 else a n / 120
  (∀ n, ∃ z : ℤ, b n = (z : ℚ)) ∧
  (∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
    ∃ z : ℤ, b (m * p ^ k) - b (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ)) ∧
  (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m k : ℕ, 0 < m → 0 < k →
    ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
      (d : ℚ) * (b (m * p ^ k) - b (m * p ^ (k - 1))) =
        (p : ℚ) ^ (3 * k) * b (m * p ^ (k - 1)) * (z : ℚ)) ∧
  (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n →
    ∃ z : ℤ, b n =
      (p : ℚ) ^ ((∑ h ∈ Finset.Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
        (if p = 5 then 1 else 0)) * (z : ℚ))

/-- The partition expansion theorem for a logarithmic derivative with the
given Gauss, relative scaling, and carry estimates. The signed exponent is
retained on the right to preserve its contribution to the congruence. -/
def H2 : Prop :=
  ∀ (b : ℕ → ℚ) (E : PowerSeries ℚ) (e : (PowerSeries ℚ)ˣ),
    b 0 = 0 →
    (∀ n, ∃ z : ℤ, b n = (z : ℚ)) →
    (∀ p : ℕ, p.Prime → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z : ℤ, b (m * p ^ k) - b (m * p ^ (k - 1)) = (p : ℚ) ^ k * (z : ℚ)) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) * (b (m * p ^ k) - b (m * p ^ (k - 1))) =
          (p : ℚ) ^ (3 * k) * b (m * p ^ (k - 1)) * (z : ℚ)) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n →
      ∃ z : ℤ, b n =
        (p : ℚ) ^ ((∑ h ∈ Finset.Icc 1 k, 5 * (n % p ^ h) / p ^ h) -
          (if p = 5 then 1 else 0)) * (z : ℚ)) →
    (↑e : PowerSeries ℚ) = E → constantCoeff E = 1 →
    X * derivative ℚ E = E * PowerSeries.mk b →
    (∃ EI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) EI = E) ∧
    (∀ (r : ℤ) (p : ℕ), p.Prime → 5 ≤ p → ∀ m k : ℕ, 0 < m → 0 < k →
      ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧
        (d : ℚ) *
          (coeff (m * p ^ k) (↑(e ^ (r * (m * p ^ k : ℕ))) : PowerSeries ℚ) -
            coeff (m * p ^ (k - 1))
              (↑(e ^ (r * (m * p ^ (k - 1) : ℕ))) : PowerSeries ℚ)) =
          (p : ℚ) ^ (3 * k) * (r : ℚ) * (z : ℚ))

theorem power_coeff_integer {G : PowerSeries ℚ}
    (hG : ∃ GI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) GI = G)
    (n j : ℕ) : ∃ z : ℤ, coeff n (G ^ j) = (z : ℚ) := by
  obtain ⟨GI, rfl⟩ := hG
  refine ⟨coeff n (GI ^ j), ?_⟩
  rw [← map_pow, PowerSeries.coeff_map]
  rfl

private theorem power_coeff_sub_integer {G : PowerSeries ℚ}
    (hG : ∃ GI : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) GI = G)
    (n m j l : ℕ) : ∃ z : ℤ, coeff n (G ^ j) - coeff m (G ^ l) = (z : ℚ) := by
  obtain ⟨x, hx⟩ := power_coeff_integer hG n j
  obtain ⟨y, hy⟩ := power_coeff_integer hG m l
  exact ⟨x - y, by rw [hx, hy, Int.cast_sub]⟩

private theorem clear_prime_denominator {p t : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : ∃ a : ℤ, x = (a : ℚ))
    (h : ∃ z d : ℤ, ¬ (p : ℤ) ∣ d ∧ (d : ℚ) * x = (p : ℚ) ^ t * (z : ℚ)) :
    ∃ z : ℤ, x = (p : ℚ) ^ t * (z : ℚ) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨z, d, hd, h⟩ := h
  have heq : d * a = (p : ℤ) ^ t * z := by exact_mod_cast h
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdiv : (p : ℤ) ^ t ∣ d * a := ⟨z, heq⟩
  obtain ⟨w, hw⟩ := hp'.pow_dvd_of_dvd_mul_left t hd hdiv
  exact ⟨w, by exact_mod_cast hw⟩

private theorem signed_pow_nat {E : PowerSeries ℚ} (e : (PowerSeries ℚ)ˣ)
    (he : (↑e : PowerSeries ℚ) = E) (r n : ℕ) :
    (↑(e ^ ((r : ℤ) * (n : ℤ))) : PowerSeries ℚ) = E ^ (r * n) := by
  rw [← Int.natCast_mul, zpow_natCast, Units.val_pow_eq_pow_val, he]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a008978.main := by
  intro h1 h2 E F hE₀ hE hF₀ hF
  let b : ℕ → ℚ := fun n => if n = 0 then 0 else a n / 120
  change X * derivative ℚ E = E * PowerSeries.mk b at hE
  change _ ∧ _ ∧ _ ∧ _ at h1
  obtain ⟨hBI, hGauss, hRatio, hCarry⟩ := h1
  have hb₀ : b 0 = 0 := by simp [b]
  have heUnit : IsUnit E := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hE₀])
  obtain ⟨e, he⟩ := heUnit
  obtain ⟨hEI, hEcong⟩ := h2 b E e hb₀ hBI hGauss hRatio hCarry he hE₀ hE
  have hA (n : ℕ) (hn : 0 < n) : a n = 120 * b n := by
    simp only [b, if_neg hn.ne']
    ring
  have hF' (n : ℕ) (hn : 0 < n) : coeff n (F ^ (120 * n)) = (120 : ℚ) * b n :=
    (hF n).trans (hA n hn)
  obtain ⟨hFI, hBridge⟩ := PowerSeries.bala_inversion_transfer b E F e he hE₀ hE hF₀ hF' hEI
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simpa using power_coeff_integer hEI n 1
  · intro n
    simpa using power_coeff_integer hFI n 1
  · intro r hr p hp hp₅ m hm k hk
    let N : ℕ := m * p ^ k
    let M : ℕ := m * p ^ (k - 1)
    have hN : 0 < N := Nat.mul_pos hm (pow_pos hp.pos _)
    have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
    change (∃ z : ℤ, coeff N (E ^ (r * N)) - coeff M (E ^ (r * M)) =
      (p : ℚ) ^ (3 * k) * (z : ℚ)) ∧
      (∃ z : ℤ, coeff N (F ^ (r * N)) - coeff M (F ^ (r * M)) =
        (p : ℚ) ^ (3 * k) * (z : ℚ))
    constructor
    · apply clear_prime_denominator hp (power_coeff_sub_integer hEI N M (r * N) (r * M))
      obtain ⟨z, d, hd, h⟩ := hEcong (r : ℤ) p hp hp₅ m k hm hk
      change (d : ℚ) * (coeff N (↑(e ^ ((r : ℤ) * (N : ℤ)))) -
        coeff M (↑(e ^ ((r : ℤ) * (M : ℤ))))) = (p : ℚ) ^ (3 * k) * ((r : ℤ) : ℚ) * z at h
      rw [signed_pow_nat e he r N, signed_pow_nat e he r M] at h
      exact ⟨(r : ℤ) * z, d, hd, by rw [h, Int.cast_mul]; ring⟩
    · apply clear_prime_denominator hp (power_coeff_sub_integer hFI N M (r * N) (r * M))
      by_cases hr₁₂₀ : r = 120
      · obtain ⟨z, d, hd, h⟩ := hRatio p hp hp₅ m k hm hk
        obtain ⟨zM, hzM⟩ := hBI M
        change b M = (zM : ℚ) at hzM
        change (d : ℚ) * (b N - b M) = (p : ℚ) ^ (3 * k) * b M * (z : ℚ) at h
        refine ⟨120 * zM * z, d, hd, ?_⟩
        rw [hr₁₂₀, hF' N hN, hF' M hM]
        calc
          (d : ℚ) * (120 * b N - 120 * b M) = 120 * ((d : ℚ) * (b N - b M)) := by ring
          _ = (p : ℚ) ^ (3 * k) * ((120 * zM * z : ℤ) : ℚ) := by
            rw [h, hzM]
            push_cast
            ring
      · let s : ℤ := (r : ℤ) - 120
        let L : ℚ := coeff N (↑(e ^ (s * (N : ℤ)))) - coeff M (↑(e ^ (s * (M : ℤ))))
        let R : ℚ := coeff N (F ^ (r * N)) - coeff M (F ^ (r * M))
        have hs : (s : ℚ) = (r : ℚ) - 120 := by simp [s]
        have hs₀ : (s : ℚ) ≠ 0 := by
          rw [hs, sub_ne_zero]
          exact_mod_cast hr₁₂₀
        have hscale : (s : ℚ) * R = (r : ℚ) * L := by
          rw [hs]
          simpa [R, L, s, mul_sub] using
            congrArg₂ (· - ·) (hBridge r N hN) (hBridge r M hM)
        obtain ⟨z, d, hd, h⟩ := hEcong s p hp hp₅ m k hm hk
        change (d : ℚ) * L = (p : ℚ) ^ (3 * k) * (s : ℚ) * (z : ℚ) at h
        refine ⟨(r : ℤ) * z, d, hd, ?_⟩
        change (d : ℚ) * R = (p : ℚ) ^ (3 * k) * (((r : ℤ) * z : ℤ) : ℚ)
        apply mul_left_cancel₀ hs₀
        calc
          (s : ℚ) * ((d : ℚ) * R) = (d : ℚ) * ((s : ℚ) * R) := by ring
          _ = (r : ℚ) * ((d : ℚ) * L) := by rw [hscale]; ring
          _ = (s : ℚ) * ((p : ℚ) ^ (3 * k) * (((r : ℤ) * z : ℤ) : ℚ)) := by
            rw [h]
            push_cast
            ring

end OMA.R_oeis_a008978_R2
