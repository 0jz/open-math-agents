import OMAStatements.S_mo_140773
import Mathlib

namespace OMA.W273_140773
open Polynomial

noncomputable def Q : ℤ[X] := X ^ 4 - 2 * X ^ 3 - 2 * X + 1
noncomputable def Q1 : ℤ[X] := X ^ 4 + 2 * X ^ 3 - 4 * X - 2

theorem Q1_natDegree : Q1.natDegree = 4 := by
  unfold Q1; compute_degree!

theorem Q1_monic : Q1.Monic := by
  unfold Q1; monicity!

theorem Q_monic : Q.Monic := by
  unfold Q; monicity!

theorem Q_natDegree : Q.natDegree = 4 := by
  unfold Q; compute_degree!

theorem taylor_Q : taylor 1 Q = Q1 := by
  rw [taylor_apply]
  unfold Q Q1
  simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp, map_one]
  ring

theorem Q1_irred : Irreducible Q1 := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  refine Polynomial.IsEisensteinAt.irreducible (𝓟 := Ideal.span {(2 : ℤ)}) ?_ hP
    Q1_monic.isPrimitive (by rw [Q1_natDegree]; norm_num)
  refine Q1_monic.isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_
  · intro n hn
    rw [Q1_natDegree] at hn
    rw [Ideal.mem_span_singleton]
    unfold Q1
    interval_cases n <;> simp [coeff_X, coeff_X_pow]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    unfold Q1
    simp [coeff_X, coeff_X_pow]

theorem Q_irred : Irreducible Q := by
  have := Q1_irred
  rw [← taylor_Q] at this
  exact (MulEquiv.irreducible_iff (taylorEquiv (1 : ℤ))).mp this

theorem Q_reverse : Q.reverse = Q := by
  rw [Polynomial.reverse, Q_natDegree]
  unfold Q
  simp [reflect_add, reflect_sub, reflect_monomial, reflect_one]
  have h3 : reflect 4 ((2 : ℤ[X]) * X ^ 3) = 2 * X := by
    rw [show (2 : ℤ[X]) * X ^ 3 = C 2 * X ^ 3 by simp, reflect_C_mul_X_pow, revAt_le (by norm_num)]
    simp
  have h1 : reflect 4 ((2 : ℤ[X]) * X) = 2 * X ^ 3 := by
    rw [show (2 : ℤ[X]) * X = C 2 * X ^ 1 by simp, reflect_C_mul_X_pow, revAt_le (by norm_num)]
    simp
  rw [h3, h1]; ring


theorem Q_eval (z : ℂ) : Q.eval₂ (Int.castRingHom ℂ) z = z ^ 4 - 2 * z ^ 3 - 2 * z + 1 := by
  unfold Q; simp

theorem Q_aeval (x : ℝ) : aeval x Q = x ^ 4 - 2 * x ^ 3 - 2 * x + 1 := by
  unfold Q; simp [Polynomial.aeval_def]

theorem norm_le_of (z : ℂ) (h : z.re * z.re + z.im * z.im ≤ 1) : ‖z‖ ≤ 1 := by
  have h1 : ‖z‖ ^ 2 ≤ 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; exact h
  nlinarith [norm_nonneg z]

theorem norm_eq_of (z : ℂ) (h : z.re * z.re + z.im * z.im = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; exact h
  have := norm_nonneg z
  nlinarith

end OMA.W273_140773

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_140773.main := by
  intro h
  -- real constants
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3lt : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set y1 : ℝ := 1 + Real.sqrt 3 with hy1
  set y2 : ℝ := 1 - Real.sqrt 3 with hy2
  have hd : 0 ≤ y1 ^ 2 - 4 := by nlinarith
  set s : ℝ := Real.sqrt (y1 ^ 2 - 4) with hsdef
  have hs : s ^ 2 = y1 ^ 2 - 4 := Real.sq_sqrt hd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set a : ℝ := (y1 + s) / 2 with hadef
  set b : ℝ := (y1 - s) / 2 with hbdef
  have ha1 : 1 < a := by rw [hadef]; linarith
  have hab : a * b = 1 := by rw [hadef, hbdef]; linear_combination (-1/4 : ℝ) * hs
  have hb1 : b < 1 := by
    rw [hbdef]
    nlinarith
  have hb0 : 0 < b := by nlinarith
  have hquad : a ^ 2 - y1 * a + 1 = 0 := by rw [hadef]; linear_combination (1/4 : ℝ) * hs
  have haev : aeval a OMA.W273_140773.Q = 0 := by
    rw [OMA.W273_140773.Q_aeval]
    linear_combination (a ^ 2 - y2 * a + 1) * hquad + a ^ 2 * h3
  have haint : IsIntegral ℤ a := ⟨OMA.W273_140773.Q, OMA.W273_140773.Q_monic, haev⟩
  have hmin : OMA.W273_140773.Q = minpoly ℤ a := by
    have d1 : minpoly ℤ a ∣ OMA.W273_140773.Q := minpoly.isIntegrallyClosed_dvd haint haev
    have d2 : OMA.W273_140773.Q ∣ minpoly ℤ a :=
      (minpoly.irreducible haint).dvd_symm OMA.W273_140773.Q_irred d1
    exact Polynomial.eq_of_monic_of_associated OMA.W273_140773.Q_monic (minpoly.monic haint)
      (associated_of_dvd_dvd d2 d1)
  -- complex facts
  set r : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) with hrdef
  have hr : r ^ 2 = 3 := by
    rw [hrdef, ← Complex.ofReal_pow, h3]; norm_num
  have hfac : ∀ z : ℂ, z ^ 4 - 2 * z ^ 3 - 2 * z + 1 =
      (z ^ 2 - (1 + r) * z + 1) * (z ^ 2 - (1 - r) * z + 1) := by
    intro z; linear_combination (z ^ 2) * hr
  have hy2sq : y2 ^ 2 < 4 := by nlinarith
  have hcirc : ∀ z : ℂ, z ^ 2 - (1 - r) * z + 1 = 0 → z.re * z.re + z.im * z.im = 1 := by
    intro z hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [pow_two, hrdef] at hre him
    have him' : z.im * (2 * z.re - y2) = 0 := by rw [hy2]; linear_combination him
    rcases mul_eq_zero.mp him' with h0 | h0
    · rw [h0] at hre
      exfalso
      nlinarith [sq_nonneg (z.re - y2 / 2)]
    · have hx : z.re = y2 / 2 := by linarith
      rw [hx] at hre ⊢
      rw [hy2] at hre ⊢
      nlinarith
  have hhyp : ∃ a : ℝ, 1 < a ∧ IsIntegral ℤ a ∧ OMA.W273_140773.Q = minpoly ℤ a ∧
      (∀ z : ℂ, OMA.W273_140773.Q.eval₂ (Int.castRingHom ℂ) z = 0 →
        z ≠ (a : ℂ) → ‖z‖ ≤ 1) ∧
      (∃ z : ℂ, OMA.W273_140773.Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ = 1) := by
    refine ⟨a, ha1, haint, hmin, ?_, ?_⟩
    · intro z hz hza
      rw [OMA.W273_140773.Q_eval, hfac] at hz
      rcases mul_eq_zero.mp hz with h1 | h1
      · have hfz : (z - (a : ℂ)) * (z - (b : ℂ)) = 0 := by
          have e1 : ((a : ℂ) + (b : ℂ)) = 1 + r := by
            rw [hrdef, ← Complex.ofReal_add, hadef, hbdef, hy1]; push_cast; ring
          have e2 : (a : ℂ) * (b : ℂ) = 1 := by rw [← Complex.ofReal_mul, hab]; simp
          linear_combination h1 - z * e1 + e2
        rcases mul_eq_zero.mp hfz with h2 | h2
        · exact absurd (sub_eq_zero.mp h2) hza
        · rw [sub_eq_zero.mp h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
          exact hb1.le
      · exact OMA.W273_140773.norm_le_of z (hcirc z h1).le
    · set t : ℝ := Real.sqrt (1 - y2 ^ 2 / 4) with htdef
      have ht : t ^ 2 = 1 - y2 ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
      have hz0 : (⟨y2 / 2, t⟩ : ℂ) ^ 2 - (1 - r) * (⟨y2 / 2, t⟩ : ℂ) + 1 = 0 := by
        apply Complex.ext
        · simp [pow_two, hrdef]
          rw [hy2] at ht ⊢
          nlinarith
        · simp [pow_two, hrdef]
          rw [hy2]
          ring
      refine ⟨⟨y2 / 2, t⟩, ?_, ?_⟩
      · rw [OMA.W273_140773.Q_eval, hfac, hz0, mul_zero]
      · exact OMA.W273_140773.norm_eq_of _ (hcirc _ hz0)
  obtain ⟨c, hc1, hcint, hcmin, _⟩ := h (-(X * OMA.W273_140773.Q)) OMA.W273_140773.Q 0
    (by rw [reverse_neg, reverse_X_mul, OMA.W273_140773.Q_reverse]; ring) hhyp
  have hmon : (-(X * OMA.W273_140773.Q)).Monic := hcmin ▸ minpoly.monic hcint
  have hlc : (-(X * OMA.W273_140773.Q)).leadingCoeff = -1 := by
    rw [leadingCoeff_neg, leadingCoeff_mul, leadingCoeff_X,
      OMA.W273_140773.Q_monic.leadingCoeff]; norm_num
  rw [hmon.leadingCoeff] at hlc
  norm_num at hlc

