import OMAStatements.S_mo_194343
import Mathlib

open scoped NumberField

namespace OMA.S_mo_194343

private lemma norm_mem_ideal_of_mem {K : Type} [Field K] [NumberField K]
    {x : 𝓞 K} {P : Ideal (𝓞 K)} (hx : x ∈ P) :
    algebraMap ℤ (𝓞 K) (Algebra.norm ℤ x) ∈ P := by
  let B := Module.Free.chooseBasis ℤ (𝓞 K)
  let M := Algebra.leftMulMatrix B x
  have hdet : Algebra.norm ℤ x = M.det := Algebra.norm_eq_matrix_det B x
  let q : Polynomial ℤ := M.charpoly
  have hqM : Polynomial.aeval M q = 0 := Matrix.aeval_self_charpoly M
  have hqx : Polynomial.aeval x q = 0 := by
    have hmap : Algebra.leftMulMatrix B (Polynomial.aeval x q) = 0 := by
      rw [← Polynomial.aeval_algHom_apply (Algebra.leftMulMatrix B) x q]
      exact hqM
    have h1 := congrArg (fun N => N.mulVec (B.repr 1)) hmap
    rw [Algebra.leftMulMatrix_mulVec_repr, mul_one, Matrix.zero_mulVec] at h1
    exact B.repr.injective (by simpa using h1)
  have hsplit : q = Polynomial.X * q.divX + Polynomial.C (q.coeff 0) :=
    (Polynomial.X_mul_divX_add q).symm
  have hev := congrArg (Polynomial.aeval x) hsplit
  rw [hqx, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  have hcoeff0_mem : algebraMap ℤ (𝓞 K) (q.coeff 0) ∈ P := by
    have hneg : algebraMap ℤ (𝓞 K) (q.coeff 0) = -(x * Polynomial.aeval x q.divX) :=
      eq_neg_of_add_eq_zero_right hev.symm
    rw [hneg]
    exact P.neg_mem (P.mul_mem_right _ hx)
  have hcoeff0_eq : q.coeff 0 = (-1 : ℤ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) * M.det := by
    rw [Polynomial.coeff_zero_eq_eval_zero, show q = M.charpoly from rfl, Matrix.charpoly]
    change Polynomial.evalRingHom 0 (Matrix.det (Matrix.charmatrix M)) = _
    rw [RingHom.map_det]
    have hmat : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix (Matrix.charmatrix M) = -M := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix,
        Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.neg_apply, map_sub,
        Polynomial.coe_evalRingHom, Polynomial.eval_C]
      split_ifs <;> simp
    rw [hmat, Matrix.det_neg]
  rw [hdet]
  have hsign : (-1 : ℤ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) *
      ((-1 : ℤ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) * M.det) = M.det := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← hsign, map_mul, ← hcoeff0_eq]
  exact P.mul_mem_left _ hcoeff0_mem

private lemma exists_prime_over_of_dvd_norm {K : Type} [Field K] [NumberField K]
    {x : 𝓞 K} {l : ℕ} (hl : l.Prime) (hdvd : (l : ℤ) ∣ Algebra.norm ℤ x) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧
      P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ x ∈ P := by
  let I : Ideal (𝓞 K) := Ideal.span {x, (l : 𝓞 K)}
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 K) ∈ I := by rw [htop]; trivial
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨a, b, hab⟩ := h1
    have hmod : (l : ℤ) ∣ Algebra.norm ℤ (a * x) - 1 := by
      have heq : a * x = 1 + (-(b : 𝓞 K)) * (l : 𝓞 K) := by
        have : a * x = 1 - b * (l : 𝓞 K) := eq_sub_of_add_eq hab
        rw [this]; ring
      let B := Module.Free.chooseBasis ℤ (𝓞 K)
      let M := Algebra.leftMulMatrix B (a * x)
      have hdet : Algebra.norm ℤ (a * x) = M.det := Algebra.norm_eq_matrix_det B (a * x)
      rw [hdet]
      let f : ℤ →+* ZMod l := Int.castRingHom (ZMod l)
      suffices hf : f (M.det - 1) = 0 by
        have h1 : ((M.det - 1 : ℤ) : ZMod l) = 0 := hf
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (M.det - 1) l).mp h1
      rw [map_sub, map_one, RingHom.map_det]
      have hM_id : f.mapMatrix M = 1 := by
        ext i j
        have hmul : a * x * B j = B j + (l : ℤ) • (-(b * B j)) := by
          rw [heq, add_mul, one_mul, zsmul_eq_mul]
          simp only [Int.cast_natCast]; ring
        have hrepr : B.repr (a * x * B j) i = B.repr (B j) i + (l : ℤ) * B.repr (-(b * B j)) i := by
          rw [hmul, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have hij : M i j = (if i = j then (1 : ℤ) else 0) + (l : ℤ) * B.repr (-(b * B j)) i := by
          rw [show M i j = B.repr (a * x * B j) i from Algebra.leftMulMatrix_eq_repr_mul B (a * x) i j]
          rw [hrepr, B.repr_self, Finsupp.single_apply, eq_comm]
          congr 1; simp [eq_comm]
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hij, map_add, map_mul, Matrix.one_apply]
        have hfl : f (l : ℤ) = 0 := by simp [f]
        rw [hfl, zero_mul, add_zero]
        split_ifs <;> simp
      rw [hM_id, Matrix.det_one, sub_self]
    have hdvd_ax : (l : ℤ) ∣ Algebra.norm ℤ (a * x) := by
      rw [map_mul]
      exact dvd_mul_of_dvd_right hdvd _
    have hdvd_1 : (l : ℤ) ∣ 1 := by
      have := dvd_sub hdvd_ax hmod
      simpa using this
    have hl1 : l ∣ 1 := Int.natCast_dvd_natCast.mp hdvd_1
    exact hl.not_dvd_one hl1
  obtain ⟨P, hP_max, hIP⟩ := Ideal.exists_le_maximal I hI_ne
  refine ⟨P, hP_max.isPrime, ?_, hIP (Ideal.subset_span (by simp))⟩
  have hl_mem : (l : ℤ) ∈ P.under ℤ := by
    rw [Ideal.mem_comap]
    simpa using hIP (Ideal.subset_span (by simp : (l : 𝓞 K) ∈ ({x, (l : 𝓞 K)} : Set (𝓞 K))))
  have hle : Ideal.span ({(l : ℤ)} : Set ℤ) ≤ P.under ℤ :=
    Ideal.span_le.mpr (by simpa using hl_mem)
  have hprime_l : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hmax_l : (Ideal.span ({(l : ℤ)} : Set ℤ)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hprime_l.irreducible
  have hunder_ne : P.under ℤ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℤ) ∈ P.under ℤ := by rw [htop]; trivial
    rw [Ideal.mem_comap, map_one] at h1
    exact hP_max.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  exact (hmax_l.eq_of_le hunder_ne hle).symm

private lemma solution_aux : ∀ (p : ℕ), p.Prime → 3 < p →
    ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
      (z : 𝓞 K), IsPrimitiveRoot z p →
      (∀ l : ℕ, l.Prime → (Occurs (p := p) z l ↔ l ∣ normProduct (p := p) z)) ∧
        ¬ Occurs (p := p) z p := by
  classical
  intro p hp hp3 K _ _ _ z hz
  constructor
  · intro l hl
    constructor
    · rintro ⟨I, hI_ne, P, hP_prime, hP_under, hI_mem⟩
      have hnorm_mem : Algebra.norm ℤ (rootSum z I) ∈ P.under ℤ := by
        rw [Ideal.mem_comap]
        exact norm_mem_ideal_of_mem hI_mem
      rw [hP_under, Ideal.mem_span_singleton] at hnorm_mem
      have hl_dvd_abs : l ∣ (Algebra.norm ℤ (rootSum z I)).natAbs :=
        Int.natCast_dvd.mp hnorm_mem
      unfold normProduct
      have hI_in : I ∈ Finset.univ.filter (fun J : Finset (Fin (p - 1)) => rootSum z J ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI_ne⟩
      exact dvd_trans hl_dvd_abs (Finset.dvd_prod_of_mem _ hI_in)
    · intro hdvd
      unfold normProduct at hdvd
      have hprime_l : Prime l := Nat.prime_iff.mp hl
      obtain ⟨I, hI_in, hl_dvd⟩ := hprime_l.dvd_finsetProd_iff _ |>.mp hdvd
      rw [Finset.mem_filter] at hI_in
      have hdvd_int : (l : ℤ) ∣ Algebra.norm ℤ (rootSum z I) :=
        Int.natCast_dvd.mpr hl_dvd
      obtain ⟨P, hP_prime, hP_under, hmem⟩ := exists_prime_over_of_dvd_norm hl hdvd_int
      exact ⟨I, hI_in.2, P, hP_prime, hP_under, hmem⟩
  · rintro ⟨I, hI_ne, P, hP_prime, hP_under, hI_mem⟩
    have : P.IsPrime := hP_prime
    let q := Ideal.Quotient.mk P
    have : CharP (𝓞 K ⧸ P) p := by
      refine ⟨fun n => ?_⟩
      change q (n : 𝓞 K) = 0 ↔ p ∣ n
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have h1 : (n : 𝓞 K) ∈ P ↔ (n : ℤ) ∈ P.under ℤ := by
        rw [Ideal.mem_comap]; simp
      rw [h1, hP_under, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
    have hzp : q (z - 1) ^ p = 0 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [map_sub, map_one, sub_pow_char, one_pow, ← map_pow, hz.pow_eq_one, map_one, sub_self]
    have hz1 : q z = 1 := by
      have h0 : q (z - 1) = 0 := eq_zero_of_pow_eq_zero hzp
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0
    have hsum_q : q (rootSum z I) = (I.card : 𝓞 K ⧸ P) := by
      unfold rootSum
      rw [map_sum]
      simp only [map_pow, hz1, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_zero : (I.card : 𝓞 K ⧸ P) = 0 := by
      rw [← hsum_q]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hI_mem
    have hp_dvd : p ∣ I.card := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p I.card).mp hcard_zero
    have hcard_lt : I.card < p := by
      have hle : I.card ≤ Fintype.card (Fin (p - 1)) := Finset.card_le_univ I
      rw [Fintype.card_fin] at hle
      omega
    have hcard_zero' : I.card = 0 := Nat.eq_zero_of_dvd_of_lt hp_dvd hcard_lt
    have hI_empty : I = ∅ := Finset.card_eq_zero.mp hcard_zero'
    rw [hI_empty] at hI_ne
    exact hI_ne (by simp [rootSum])

end OMA.S_mo_194343

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := OMA.S_mo_194343.solution_aux
