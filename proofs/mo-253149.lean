import OMAStatements.S_mo_253149
import Mathlib

namespace OMA.S_mo_253149

open LaurentPolynomial

private lemma exists_nonconst_unit :
    ∃ f : LaurentPolynomial ℂ, IsUnit f ∧ ∀ c : ℂ, f ≠ C c := by
  refine ⟨T 1, isUnit_T 1, fun c h => ?_⟩
  have h1 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) h
  simp at h1

private lemma poly_dvd_X_pow :
    ∀ (N : ℕ) (p q : Polynomial ℂ), p * q = Polynomial.X ^ N →
      ∃ (a : ℂ) (k : ℕ), a ≠ 0 ∧ p = Polynomial.C a * Polynomial.X ^ k
  | 0, p, q, hpq => by
    have hu : IsUnit p := isUnit_iff_exists_inv.mpr ⟨q, by simpa using hpq⟩
    rcases Polynomial.isUnit_iff.mp hu with ⟨a, ha, rfl⟩
    exact ⟨a, 0, ha.ne_zero, by simp⟩
  | N + 1, p, q, hpq => by
    have hev : Polynomial.eval 0 p * Polynomial.eval 0 q = 0 := by
      rw [← Polynomial.eval_mul, hpq, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero N)]
    rcases mul_eq_zero.mp hev with hp0 | hq0
    · have hX : (Polynomial.X : Polynomial ℂ) ∣ p := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hp0
      rcases hX with ⟨p', rfl⟩
      have hmul : Polynomial.X * (p' * q) = Polynomial.X * Polynomial.X ^ N := by
        calc Polynomial.X * (p' * q) = Polynomial.X * p' * q := by ring
          _ = Polynomial.X ^ (N + 1) := hpq
          _ = Polynomial.X * Polynomial.X ^ N := by rw [pow_succ']
      have hp'q : p' * q = Polynomial.X ^ N :=
        mul_left_cancel₀ Polynomial.X_ne_zero hmul
      rcases poly_dvd_X_pow N p' q hp'q with ⟨a, k, ha, rfl⟩
      exact ⟨a, k + 1, ha, by ring⟩
    · have hX : (Polynomial.X : Polynomial ℂ) ∣ q := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hq0
      rcases hX with ⟨q', rfl⟩
      have hmul : Polynomial.X * (p * q') = Polynomial.X * Polynomial.X ^ N := by
        calc Polynomial.X * (p * q') = p * (Polynomial.X * q') := by ring
          _ = Polynomial.X ^ (N + 1) := hpq
          _ = Polynomial.X * Polynomial.X ^ N := by rw [pow_succ']
      have hpq' : p * q' = Polynomial.X ^ N :=
        mul_left_cancel₀ Polynomial.X_ne_zero hmul
      exact poly_dvd_X_pow N p q' hpq'

private lemma unit_eq_C_mul_T {f : LaurentPolynomial ℂ} (hf : IsUnit f) :
    ∃ (a : ℂ) (n : ℤ), a ≠ 0 ∧ f = C a * T n := by
  rcases hf with ⟨u, rfl⟩
  have hmul : (u : LaurentPolynomial ℂ) * (↑u⁻¹ : LaurentPolynomial ℂ) = 1 := u.mul_inv
  obtain ⟨n, p, hp⟩ := (u : LaurentPolynomial ℂ).exists_T_pow
  obtain ⟨m, q, hq⟩ := (↑u⁻¹ : LaurentPolynomial ℂ).exists_T_pow
  have hto : Polynomial.toLaurent (p * q) = Polynomial.toLaurent (Polynomial.X ^ (n + m)) := by
    rw [map_mul, hp, hq]
    calc (u : LaurentPolynomial ℂ) * T n * ((↑u⁻¹ : LaurentPolynomial ℂ) * T m)
        = ((u : LaurentPolynomial ℂ) * (↑u⁻¹ : LaurentPolynomial ℂ)) * (T n * T m) := by ring
      _ = 1 * T ((n : ℤ) + (m : ℤ)) := by rw [hmul, ← T_add]
      _ = T ((n + m : ℕ) : ℤ) := by rw [one_mul, Nat.cast_add]
      _ = (T 1) ^ (n + m) := by rw [T_pow, mul_one]
      _ = Polynomial.toLaurent (Polynomial.X ^ (n + m)) := by rw [map_pow, Polynomial.toLaurent_X]
  have hpq : p * q = Polynomial.X ^ (n + m) := Polynomial.toLaurent_injective hto
  rcases poly_dvd_X_pow (n + m) p q hpq with ⟨a, k, ha, rfl⟩
  refine ⟨a, (k : ℤ) - (n : ℤ), ha, ?_⟩
  have h1 : (u : LaurentPolynomial ℂ) * T n = C a * T k := by
    rw [← hp, map_mul, Polynomial.toLaurent_C, map_pow, Polynomial.toLaurent_X, T_pow, mul_one]
  calc (u : LaurentPolynomial ℂ) = (u : LaurentPolynomial ℂ) * T n * T (-n) := by
        rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    _ = C a * T k * T (-n) := by rw [h1]
    _ = C a * T ((k : ℤ) - (n : ℤ)) := by rw [mul_T_assoc, sub_eq_add_neg]

private lemma invert_fixed_unit :
    ∀ f : LaurentPolynomial ℂ, IsUnit f →
      (∃ c : ℂ, c ≠ 0 ∧ invert f = C c * f) →
      ∃ c : ℂ, c ≠ 0 ∧ f = C c := by
  intro f hf ⟨c, hc, hinv⟩
  rcases unit_eq_C_mul_T hf with ⟨a, n, ha, rfl⟩
  have h1 : invert (C a * T n) = C a * T (-n) := by
    rw [map_mul, invert_C, invert_T]
  have h2 : C c * (C a * T n) = C (c * a) * T n := by
    rw [← mul_assoc, ← map_mul]
  rw [h1, h2] at hinv
  have hT : T (-2 * n) = C c := by
    have hmul := congrArg (fun p : LaurentPolynomial ℂ => C a⁻¹ * p * T (-n)) hinv
    have hlhs : C a⁻¹ * (C a * T (-n)) * T (-n) = T (-2 * n) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, ← T_add]
      congr 1; ring
    have hrhs : C a⁻¹ * (C (c * a) * T n) * T (-n) = C c := by
      rw [← mul_assoc, ← map_mul, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
      congr 1
      field_simp [ha]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hn0 : n = 0 := by
    by_contra hne
    have hcoeff := congrArg (fun p : LaurentPolynomial ℂ => p.coeff (-2 * n)) hT
    simp [hne] at hcoeff
  subst hn0
  refine ⟨a, ha, ?_⟩
  simp

end OMA.S_mo_253149

theorem OMA.solution : type_of% @OMA.S_mo_253149.main :=
  ⟨OMA.S_mo_253149.exists_nonconst_unit, OMA.S_mo_253149.invert_fixed_unit⟩
