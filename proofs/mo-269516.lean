import OMAStatements.S_mo_269516
import Mathlib

namespace OMA.S_mo_269516

open Polynomial

private lemma span_eq_aux {R : Type*} [CommRing R] (w x : R) (hw2 : w ^ 2 = x ^ 4 + x) :
    Ideal.span ({w - x ^ 2} : Set R) = Ideal.span ({x, w} : Set R) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ rfl
    have hx : x ∈ Ideal.span ({x, w} : Set R) := Ideal.subset_span (Set.mem_insert _ _)
    have hw : w ∈ Ideal.span ({x, w} : Set R) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hx2 : x ^ 2 ∈ Ideal.span ({x, w} : Set R) := by
      rw [sq]
      exact Ideal.mul_mem_left _ x hx
    exact Ideal.sub_mem _ hw hx2
  · rw [Ideal.span_le]
    have hwx : w - x ^ 2 ∈ Ideal.span ({w - x ^ 2} : Set R) :=
      Ideal.subset_span (Set.mem_singleton _)
    have hx_mem : x ∈ Ideal.span ({w - x ^ 2} : Set R) := by
      have hfac : (w + x ^ 2) * (w - x ^ 2) = x := by
        have h1 : (w + x ^ 2) * (w - x ^ 2) = w ^ 2 - x ^ 4 := by ring
        rw [h1, hw2]; ring
      have hmem := Ideal.mul_mem_left (Ideal.span ({w - x ^ 2} : Set R)) (w + x ^ 2) hwx
      rwa [hfac] at hmem
    rintro y (hy | hy)
    · rw [hy]; exact hx_mem
    · rw [hy]
      have hfac : (w - x ^ 2) + x * x = w := by ring
      have hmem := Ideal.add_mem (Ideal.span ({w - x ^ 2} : Set R)) hwx
        (Ideal.mul_mem_left (Ideal.span ({w - x ^ 2} : Set R)) x hx_mem)
      rwa [hfac] at hmem

private lemma ring_id3 {R : Type*} [CommRing R] (a b c d : R) :
    (a + b) - (c + d) = (a - c) + (b - d) := by ring

theorem solution_aux : type_of% @OMA.S_mo_269516.main := by
  let w : AdjoinRoot P := AdjoinRoot.root P
  let x : AdjoinRoot P := AdjoinRoot.of P X
  have hw2 : w ^ 2 = x ^ 4 + x := by
    have hr := AdjoinRoot.eval₂_root P
    simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at hr
    have hof : AdjoinRoot.of P (X ^ 4 + X) = x ^ 4 + x := by
      simp [x, map_add, map_pow]
    rw [hof] at hr
    exact sub_eq_zero.mp hr
  have hofX2 : AdjoinRoot.of P (X ^ 2) = x ^ 2 := by
    simp [x, map_pow]
  have hspan_eq : Ideal.span ({w - x ^ 2} : Set (AdjoinRoot P)) =
      Ideal.span ({x, w} : Set (AdjoinRoot P)) := span_eq_aux w x hw2
  let ev0 : AdjoinRoot P →+* ℂ :=
    AdjoinRoot.lift (Polynomial.evalRingHom (0 : ℂ)) (0 : ℂ) (by
      simp [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C])
  have hker : RingHom.ker ev0 = Ideal.span ({x, w} : Set (AdjoinRoot P)) := by
    let I : Ideal (AdjoinRoot P) := Ideal.span ({x, w} : Set (AdjoinRoot P))
    change RingHom.ker ev0 = I
    apply le_antisymm
    · intro r hr
      obtain ⟨R, rfl⟩ := AdjoinRoot.mk_surjective r
      have hsub : ∀ R : (ℂ[X])[X],
          AdjoinRoot.mk P R - AdjoinRoot.of P (C (ev0 (AdjoinRoot.mk P R))) ∈ I := by
        intro R
        induction R using Polynomial.induction_on' with
        | add p q hp hq =>
          have h1 : AdjoinRoot.mk P (p + q) - AdjoinRoot.of P (C (ev0 (AdjoinRoot.mk P (p + q)))) =
              (AdjoinRoot.mk P p - AdjoinRoot.of P (C (ev0 (AdjoinRoot.mk P p)))) +
              (AdjoinRoot.mk P q - AdjoinRoot.of P (C (ev0 (AdjoinRoot.mk P q)))) := by
            simp only [map_add]
            exact ring_id3 _ _ _ _
          rw [h1]
          exact Ideal.add_mem I hp hq
        | monomial n a =>
          cases n with
          | zero =>
            simp only [monomial_zero_left]
            have hmk : AdjoinRoot.mk P (C a) = AdjoinRoot.of P a := rfl
            rw [hmk]
            have heva : ev0 (AdjoinRoot.of P a) = a.eval 0 := by
              simp [ev0, AdjoinRoot.lift_of]
            rw [heva]
            have hdvd : X ∣ a - C (a.eval 0) := by
              have h0 : X - C (0 : ℂ) ∣ a - C (a.eval 0) := by
                rw [dvd_iff_isRoot]; simp
              simpa using h0
            obtain ⟨q, hq⟩ := hdvd
            have hdiff : AdjoinRoot.of P a - AdjoinRoot.of P (C (a.eval 0)) = x * AdjoinRoot.of P q := by
              rw [← map_sub, hq, map_mul]
            rw [hdiff]
            exact Ideal.mul_mem_right (AdjoinRoot.of P q) I
              (Ideal.subset_span (Set.mem_insert _ _))
          | succ m =>
            have hmk : AdjoinRoot.mk P (monomial (m + 1) a) = AdjoinRoot.of P a * w ^ (m + 1) := by
              rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
            rw [hmk]
            have hevw : ev0 w = 0 := by simp [ev0, w]
            rw [map_mul, map_pow, hevw, zero_pow (Nat.succ_ne_zero m), mul_zero, map_zero,
              map_zero, sub_zero, pow_succ, ← mul_assoc]
            exact Ideal.mul_mem_left I (AdjoinRoot.of P a * w ^ m)
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hmem := hsub R
      rw [RingHom.mem_ker] at hr
      rw [hr, map_zero, map_zero, sub_zero] at hmem
      exact hmem
    · rw [Ideal.span_le]
      rintro y (rfl | rfl)
      · simp [RingHom.mem_ker, ev0, x, AdjoinRoot.lift_of]
      · simp [RingHom.mem_ker, ev0, w]
  have hne : w - x ^ 2 ≠ 0 := by
    let evNeg : AdjoinRoot P →+* ℂ :=
      AdjoinRoot.lift (Polynomial.evalRingHom (-1 : ℂ)) (0 : ℂ) (by
        simp [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]; norm_num)
    intro h0
    have h1 := congrArg evNeg h0
    simp [evNeg, w, x, AdjoinRoot.lift_of] at h1
  have hprime_ideal : (Ideal.span ({w - x ^ 2} : Set (AdjoinRoot P))).IsPrime := by
    rw [hspan_eq, ← hker]
    exact RingHom.ker_isPrime ev0
  have hprime : Prime (w - x ^ 2) := (Ideal.span_singleton_prime hne).mp hprime_ideal
  rw [hofX2]
  exact ⟨hprime, hspan_eq⟩

end OMA.S_mo_269516

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := OMA.S_mo_269516.solution_aux
