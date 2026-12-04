import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2

/-!
Proof of `PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R2.H2`:
`1 + X^2` is not a square in `MvRatFunc (Fin 1) ℝ`.
Translated to `Polynomial ℝ`, clearing denominators yields `(X^2 + 1) * q^2 = p^2` with `q ≠ 0`.
Evaluating at `Complex.I` shows `X^2 + 1 ∣ p`, giving a strict `natDegree` descent on `q`.
-/

open Polynomial

private noncomputable def mvToPoly : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private noncomputable def polyToMv : Polynomial ℝ →+* MvPolynomial (Fin 1) ℝ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

private lemma polyToMv_mvToPoly (f : MvPolynomial (Fin 1) ℝ) :
    polyToMv (mvToPoly f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [mvToPoly, polyToMv]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [map_mul, map_mul, hp]
    simp [mvToPoly, polyToMv]

private lemma mvToPoly_injective : Function.Injective mvToPoly := by
  intro a b hab
  have := congrArg polyToMv hab
  rwa [polyToMv_mvToPoly, polyToMv_mvToPoly] at this

private lemma xsq_add_one_monic : ((Polynomial.X : Polynomial ℝ) ^ 2 + 1).Monic := by
  have hdeg : ((1 : Polynomial ℝ)).degree < ((Polynomial.X : Polynomial ℝ) ^ 2).degree := by
    simp
  exact (Polynomial.monic_X_pow 2).add_of_left hdeg

private lemma xsq_add_one_natDegree : ((Polynomial.X : Polynomial ℝ) ^ 2 + 1).natDegree = 2 := by
  have hdeg : ((1 : Polynomial ℝ)).natDegree < ((Polynomial.X : Polynomial ℝ) ^ 2).natDegree := by
    simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]

private lemma xsq_add_one_ne_zero : ((Polynomial.X : Polynomial ℝ) ^ 2 + 1) ≠ 0 :=
  xsq_add_one_monic.ne_zero

private lemma dvd_of_aeval_I_eq_zero {p : Polynomial ℝ}
    (hp : Polynomial.aeval Complex.I p = 0) :
    (Polynomial.X ^ 2 + 1) ∣ p := by
  set g : Polynomial ℝ := Polynomial.X ^ 2 + 1
  have hmon : g.Monic := xsq_add_one_monic
  set r : Polynomial ℝ := p %ₘ g
  have hdiv : r + g * (p /ₘ g) = p := Polynomial.modByMonic_add_div p g
  have hr_deg : r.degree < g.degree := Polynomial.degree_modByMonic_lt p hmon
  have hg_deg : g.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree xsq_add_one_ne_zero, xsq_add_one_natDegree]
    rfl
  rw [hg_deg] at hr_deg
  have hr_coeff : ∀ k : ℕ, 2 ≤ k → r.coeff k = 0 := by
    intro k hk
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le hr_deg (by exact_mod_cast hk)
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [hr_coeff (k + 2) (by omega)]
      simp
  have hgI : Polynomial.aeval Complex.I g = 0 := by
    simp [g, Complex.I_sq]
  have hrI : Polynomial.aeval Complex.I r = 0 := by
    have h := congrArg (Polynomial.aeval Complex.I) hdiv
    simp only [map_add, map_mul, hgI, zero_mul, add_zero] at h
    rw [h, hp]
  rw [hr_eq] at hrI
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hrI
  have hre := congrArg Complex.re hrI
  have him := congrArg Complex.im hrI
  simp at hre him
  have hr0 : r = 0 := by
    rw [hr_eq, hre, him]
    simp
  rw [hr0, zero_add] at hdiv
  exact ⟨p /ₘ g, hdiv.symm⟩

private lemma no_poly_sq_aux :
    ∀ n : ℕ, ∀ q p : Polynomial ℝ, q.natDegree < n → q ≠ 0 →
      (Polynomial.X ^ 2 + 1) * q ^ 2 = p ^ 2 → False
  | 0, _, _, hlt, _, _ => by omega
  | n + 1, q, p, hlt, hq0, heq => by
    have hgI : Polynomial.aeval Complex.I ((Polynomial.X : Polynomial ℝ) ^ 2 + 1) = 0 := by
      simp [Complex.I_sq]
    have hpI2 : (Polynomial.aeval Complex.I p) ^ 2 = 0 := by
      have h := congrArg (Polynomial.aeval Complex.I) heq
      simp only [map_mul, map_pow, hgI, zero_mul] at h
      exact h.symm
    have hpI : Polynomial.aeval Complex.I p = 0 := sq_eq_zero_iff.mp hpI2
    obtain ⟨p', hp'⟩ := dvd_of_aeval_I_eq_zero hpI
    have hmul : (Polynomial.X ^ 2 + 1) * q ^ 2 =
        (Polynomial.X ^ 2 + 1) * ((Polynomial.X ^ 2 + 1) * p' ^ 2) := by
      rw [heq, hp']
      ring
    have hq_eq : (Polynomial.X ^ 2 + 1) * p' ^ 2 = q ^ 2 :=
      (mul_left_cancel₀ xsq_add_one_ne_zero hmul).symm
    have hp'0 : p' ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hq_eq
      exact hq0 (sq_eq_zero_iff.mp hq_eq.symm)
    have hdeg_eq : 2 + 2 * p'.natDegree = 2 * q.natDegree := by
      have h := congrArg Polynomial.natDegree hq_eq
      rw [Polynomial.natDegree_mul xsq_add_one_ne_zero (pow_ne_zero 2 hp'0),
        xsq_add_one_natDegree, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at h
      exact h
    exact no_poly_sq_aux n p' q (by omega) hp'0 hq_eq

theorem OMA.solution :
    OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2.H2 := by
  rintro ⟨f, hf⟩
  simp only [Fin.sum_univ_one] at hf
  set x : MvRatFunc (Fin 1) ℝ := f 0
  obtain ⟨⟨P, ⟨Q, hQ⟩⟩, hx⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 1) ℝ)) x
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hmul_x : algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ) Q * x =
      algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ) P := by
    dsimp only at hx
    rw [← hx]
    exact IsLocalization.mk'_spec' (MvRatFunc (Fin 1) ℝ) P ⟨Q, hQ⟩
  have hsq :
      algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
        ((1 + MvPolynomial.X (0 : Fin 1) * MvPolynomial.X 0) * (Q * Q)) =
      algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ) (P * P) := by
    simp only [map_mul]
    rw [hf]
    calc
      x * x * (algebraMap _ _ Q * algebraMap _ _ Q) =
          (algebraMap _ _ Q * x) * (algebraMap _ _ Q * x) := by ring
      _ = algebraMap _ _ P * algebraMap _ _ P := by rw [hmul_x]
  have hmv : (1 + MvPolynomial.X (0 : Fin 1) * MvPolynomial.X 0) * (Q * Q) = P * P :=
    IsFractionRing.injective (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ) hsq
  have hX : mvToPoly (MvPolynomial.X (0 : Fin 1)) = Polynomial.X := by simp [mvToPoly]
  have hpoly : (Polynomial.X ^ 2 + 1) * (mvToPoly Q) ^ 2 = (mvToPoly P) ^ 2 := by
    have h := congrArg mvToPoly hmv
    simp only [map_mul, map_add, map_one, hX] at h
    linear_combination h
  have hq0 : mvToPoly Q ≠ 0 := by
    intro h0
    apply hQ0
    exact mvToPoly_injective (by rw [h0, map_zero])
  exact no_poly_sq_aux ((mvToPoly Q).natDegree + 1) (mvToPoly Q) (mvToPoly P) (by omega) hq0 hpoly
