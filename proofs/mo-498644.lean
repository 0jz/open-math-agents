import OMAStatements.S_mo_498644
import Mathlib

open Polynomial IntermediateField in
theorem OMA.aux_kummer : ∀ (n : ℕ), n ≠ 0 → ∀ (K : Type) [Field K] (i : K), i ^ 2 = -1 →
    ∀ (a : K), (∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) →
      Irreducible (X ^ n - C a : K[X]) := by
  intro n
  induction n using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one => intro _ K _ i hi a ha; simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    intro hn K _ i hi a ha
    have hn' : n ≠ 0 := by rintro rfl; simp at hn
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (ha p hp (dvd_mul_right _ _)))
    intro E _ _ x hx
    have hint : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    apply IH hn' K⟮x⟯ (algebraMap K K⟮x⟯ i) (by rw [← map_pow, hi]; simp)
    intro q hq hqn b hb
    have key : (Algebra.norm K b) ^ q = (-1) ^ (p + 1) * a := by
      rw [← map_pow, hb, ← adjoin.powerBasis_gen hint,
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
      simp [minpoly_gen, hx, hp.ne_zero.symm, pow_succ]
    rcases hq.eq_two_or_odd' with rfl | hqo
    · apply ha 2 hq (dvd_mul_of_dvd_right hqn p) (i ^ (p + 1) * Algebra.norm K b)
      rw [mul_pow, key, ← pow_mul, mul_comm (p + 1) 2, pow_mul, hi, ← mul_assoc, ← mul_pow]
      simp
    · apply ha q hq (dvd_mul_of_dvd_right hqn p) ((-1) ^ (p + 1) * Algebra.norm K b)
      rw [mul_pow, key, ← pow_mul, mul_comm (p + 1) q, pow_mul, hqo.neg_one_pow, ← mul_assoc,
        ← mul_pow]
      simp

open Polynomial in
theorem OMA.aux_laurent {K : Type} [Field K] {p : K[X]} (hp : Irreducible p)
    (hX : ∀ N : ℕ, ¬ p ∣ X ^ N) : Irreducible (toLaurent p) := by
  have hT : ∀ N : ℕ, (LaurentPolynomial.T (N : ℤ) : LaurentPolynomial K) = toLaurent (X ^ N) :=
    fun N => (toLaurent_X_pow N).symm
  rw [irreducible_iff]
  constructor
  · intro hu
    obtain ⟨u, hu⟩ := hu.exists_right_inv
    obtain ⟨N, u', hu'⟩ := u.exists_T_pow
    apply hX N
    refine ⟨u', ?_⟩
    apply toLaurent_injective
    rw [map_mul, hu', ← mul_assoc, hu, one_mul, hT]
  · intro f g hfg
    obtain ⟨N, f', hf⟩ := f.exists_T_pow
    obtain ⟨M, g', hg⟩ := g.exists_T_pow
    have e : f' * g' = p * X ^ (N + M) := by
      apply toLaurent_injective
      rw [map_mul, map_mul, hf, hg, hfg, pow_add, map_mul, ← hT, ← hT]
      ring
    have hpp : Prime p := hp.prime
    rcases hpp.dvd_or_dvd (Dvd.intro _ e.symm) with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · right
      have e2 : h * g' = X ^ (N + M) := mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, e])
      have hu : IsUnit (toLaurent g') := by
        apply isUnit_of_mul_isUnit_right (x := toLaurent h)
        rw [← map_mul, e2, ← hT]; exact LaurentPolynomial.isUnit_T _
      rw [hg] at hu
      exact isUnit_of_mul_isUnit_left hu
    · left
      have e2 : f' * h = X ^ (N + M) := mul_left_cancel₀ hp.ne_zero (by rw [← e]; ring)
      have hu : IsUnit (toLaurent f') := by
        apply isUnit_of_mul_isUnit_left (y := toLaurent h)
        rw [← map_mul, e2, ← hT]; exact LaurentPolynomial.isUnit_T _
      rw [hf] at hu
      exact isUnit_of_mul_isUnit_left hu

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hroots a ha n hn
  obtain ⟨ζ, hζ⟩ := hroots 4 (by norm_num)
  have hi : ζ ^ 2 = -1 := by
    have h2 : IsPrimitiveRoot (ζ ^ 2) 2 := by
      simpa using hζ.pow_of_dvd two_ne_zero (by norm_num : 2 ∣ 4)
    exact h2.eq_neg_one_of_two_right
  have ha0 : a ≠ 0 := by rintro rfl; exact ha 0 2 le_rfl (by simp)
  have hirr : Irreducible (X ^ n - C a⁻¹ : K[X]) := by
    apply OMA.aux_kummer n (by omega) K ζ hi
    intro p hp _ b hb
    apply ha b⁻¹ p hp.two_le
    rw [inv_pow, hb, inv_inv]
  have hirr2 : Irreducible (1 - C a * X ^ n : K[X]) := by
    have e : (1 - C a * X ^ n : K[X]) = C (-a) * (X ^ n - C a⁻¹) := by
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha0]; simp; ring
    rw [e]
    exact (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ (neg_ne_zero.mpr ha0)))).mpr hirr
  have hfin := OMA.aux_laurent hirr2 ?_
  · simpa using hfin
  · intro N hdvd
    have h1 : (1 - C a * X ^ n : K[X]) ∣ X := hirr2.prime.dvd_of_dvd_pow hdvd
    have h2 : Associated (1 - C a * X ^ n : K[X]) X := hirr2.associated_of_dvd irreducible_X h1
    have h3 : X ∣ (1 - C a * X ^ n : K[X]) := h2.symm.dvd
    rw [X_dvd_iff] at h3
    have hn0 : n ≠ 0 := by omega
    simp [hn0.symm] at h3
