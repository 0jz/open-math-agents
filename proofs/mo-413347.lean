import OMAStatements.S_mo_413347
import Mathlib

namespace OMA.W260

universe u

def Q (R : Type u) [Ring R] : Prop :=
  (∃ x y : R, x * y ≠ y * x) ∧ ∃ (T : Type u) (_ : CommRing T) (π : R →+* T),
    Function.Surjective π ∧ ∀ a b : R, π a = 0 → π b = 0 → a * b = 0

lemma unit_of {R T : Type u} [Ring R] [CommRing T] (π : R →+* T) (hs : Function.Surjective π)
    (hk : ∀ a b : R, π a = 0 → π b = 0 → a * b = 0) (x : R) (hx : IsUnit (π x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := hs (↑(hx.unit⁻¹) : T)
  have h1 : π x * π y = 1 := by rw [hy]; exact hx.mul_val_inv
  have h2 : π y * π x = 1 := by rw [hy]; exact hx.val_inv_mul
  have n1 : π (x * y - 1) = 0 := by rw [map_sub, map_mul, h1, map_one, sub_self]
  have n2 : π (y * x - 1) = 0 := by rw [map_sub, map_mul, h2, map_one, sub_self]
  have hr : x * (y * (1 - (x * y - 1))) = 1 := by
    have := hk _ _ n1 n1
    rw [← mul_assoc]
    calc x * y * (1 - (x * y - 1)) = 1 - (x * y - 1) * (x * y - 1) := by noncomm_ring
      _ = 1 := by rw [this, sub_zero]
  have hl : ((1 - (y * x - 1)) * y) * x = 1 := by
    have := hk _ _ n2 n2
    rw [mul_assoc]
    calc (1 - (y * x - 1)) * (y * x) = 1 - (y * x - 1) * (y * x - 1) := by noncomm_ring
      _ = 1 := by rw [this, sub_zero]
  have hlr : (1 - (y * x - 1)) * y = y * (1 - (x * y - 1)) := by
    calc (1 - (y * x - 1)) * y = ((1 - (y * x - 1)) * y) * (x * (y * (1 - (x * y - 1)))) := by
          rw [hr, mul_one]
      _ = (((1 - (y * x - 1)) * y) * x) * (y * (1 - (x * y - 1))) := by noncomm_ring
      _ = y * (1 - (x * y - 1)) := by rw [hl, one_mul]
  exact ⟨⟨x, y * (1 - (x * y - 1)), hr, by rw [← hlr]; exact hl⟩, rfl⟩

lemma P_of_Q (R : Type u) [Ring R] (h : Q R) : OMA.S_mo_413347.PropertyP R := by
  obtain ⟨-, T, _, π, hs, hk⟩ := h
  intro a ha
  have hna : π a ∈ nonunits T := fun hu => ha (unit_of π hs hk a hu)
  obtain ⟨M, hM, haM⟩ := exists_max_ideal_of_mem_nonunits hna
  refine ⟨TwoSidedIdeal.ker ((Ideal.Quotient.mk M).comp π), ?_, ?_, ?_⟩
  · rw [TwoSidedIdeal.mem_ker]
    simpa [Ideal.Quotient.eq_zero_iff_mem] using haM
  · rw [TwoSidedIdeal.mem_ker]
    simp only [RingHom.comp_apply, map_one]
    exact one_ne_zero
  · intro x y hxy
    have h' : π x * π y ∈ M := by
      rw [← map_mul, ← Ideal.Quotient.eq_zero_iff_mem]
      have := (TwoSidedIdeal.mem_ker ((Ideal.Quotient.mk M).comp π)).1 hxy
      simpa using this
    rcases hM.isPrime.mem_or_mem h' with h1 | h1
    · left
      rw [TwoSidedIdeal.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact h1
    · right
      rw [TwoSidedIdeal.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact h1

lemma Q_poly (R : Type u) [Ring R] (h : Q R) : Q (Polynomial R) := by
  obtain ⟨⟨x, y, hxy⟩, T, _, π, hs, hk⟩ := h
  refine ⟨⟨Polynomial.C x, Polynomial.C y, ?_⟩, Polynomial T, inferInstance,
    Polynomial.mapRingHom π, Polynomial.map_surjective π hs, ?_⟩
  · rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    exact fun e => hxy (Polynomial.C_injective e)
  · intro f g hf hg
    have hf' : ∀ i, π (f.coeff i) = 0 := fun i => by
      rw [← Polynomial.coeff_map]; simp only [Polynomial.coe_mapRingHom] at hf; rw [hf]; simp
    have hg' : ∀ i, π (g.coeff i) = 0 := fun i => by
      rw [← Polynomial.coeff_map]; simp only [Polynomial.coe_mapRingHom] at hg; rw [hg]; simp
    ext n
    rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
    exact Finset.sum_eq_zero fun p _ => hk _ _ (hf' _) (hg' _)

abbrev K := ULift.{u} ℤ

abbrev Tri : Subalgebra K (Matrix (Fin 2) (Fin 2) K) :=
  Matrix.blockTriangularSubalgebra K K (id : Fin 2 → Fin 2)

lemma tri_low (M : Tri.{u}) : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 :=
  M.2 (show (0 : Fin 2) < 1 by decide)

def piT : Tri.{u} →+* K × K where
  toFun M := ((M : Matrix (Fin 2) (Fin 2) K) 0 0, (M : Matrix (Fin 2) (Fin 2) K) 1 1)
  map_one' := by simp
  map_mul' a b := by
    have ha := tri_low a
    have hb := tri_low b
    simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, Prod.mk_mul_mk]
    simp
  map_zero' := by simp
  map_add' a b := by simp

lemma piT_apply (M : Tri.{u}) :
    piT M = ((M : Matrix (Fin 2) (Fin 2) K) 0 0, (M : Matrix (Fin 2) (Fin 2) K) 1 1) := rfl

lemma Q_tri : Q Tri.{u} := by
  refine ⟨?_, K × K, inferInstance, piT, ?_, ?_⟩
  · refine ⟨⟨Matrix.single 0 0 1, ?_⟩, ⟨Matrix.single 0 1 1, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro e
      have := congrArg (fun M : Tri.{u} => (M : Matrix (Fin 2) (Fin 2) K) 0 1) e
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  · rintro ⟨p, q⟩
    refine ⟨⟨Matrix.diagonal ![p, q], Matrix.blockTriangular_diagonal _⟩, ?_⟩
    rw [piT_apply]
    simp
  · intro a b ha hb
    have ha0 := tri_low a
    have hb0 := tri_low b
    rw [piT_apply, Prod.mk_eq_zero] at ha hb
    apply Subtype.ext
    ext i j
    simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ZeroMemClass.coe_zero,
      Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [ha.1, ha.2, hb.1, hb.2, ha0, hb0]

end OMA.W260

theorem OMA.solution : type_of% @OMA.S_mo_413347.main := by
  refine ⟨{R : RingCat | OMA.W260.Q R}, ⟨RingCat.of OMA.W260.Tri, OMA.W260.Q_tri⟩, ?_⟩
  intro R hR
  exact ⟨hR.1, OMA.W260.P_of_Q R hR, OMA.W260.Q_poly R hR⟩
