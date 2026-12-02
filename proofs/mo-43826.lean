import OMAStatements.S_mo_43826
import Mathlib

namespace W222
open Polynomial in
theorem geom_mul {E : Type*} [CommRing E] (θ : E) :
    PowerSeries.mk (fun i => θ ^ i) * ((1 - C θ * X : E[X]) : PowerSeries E) = 1 := by
  ext n
  rcases n with _ | k
  · simp [mul_sub, PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [mul_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X, pow_succ]

open Polynomial in
theorem lemA {E : Type*} [CommRing E] (S : Multiset E) :
    (S.map fun θ => PowerSeries.mk fun i => θ ^ i).sum *
      (((S.map fun θ => (1 - C θ * X : E[X])).prod : E[X]) : PowerSeries E) =
    (S.card : PowerSeries E) * (((S.map fun θ => (1 - C θ * X : E[X])).prod : E[X]) : PowerSeries E)
      - PowerSeries.X * ((derivative (S.map fun θ => (1 - C θ * X : E[X])).prod : E[X]) : PowerSeries E) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons θ S ih =>
    have hg := geom_mul θ
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Multiset.card_cons,
      derivative_mul] at *
    push_cast at *
    simp only [derivative_sub, derivative_one, derivative_mul, derivative_C, derivative_X] at *
    push_cast at *
    linear_combination (1 - (PowerSeries.C θ) * PowerSeries.X) * ih + ((S.map fun θ => (1 - C θ * X : E[X])).prod : PowerSeries E) * hg

open Polynomial in
theorem lemB {E : Type*} [Field E] (S : Multiset E) :
    ((S.map fun a => X - C a).prod).reverse = (S.map fun θ => (1 - C θ * X : E[X])).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : E)
  | cons θ S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih]
    congr 1
    rw [sub_eq_add_neg, ← C_neg, reverse_add_C]
    have h1 : (X : E[X]).reverse = 1 := by
      have := reverse_mul_X (1 : E[X])
      rw [one_mul] at this
      rw [this]; simpa using reverse_C (1 : E)
    rw [h1]; simp; ring
open Polynomial in
theorem lemT {k : Type*} [Field k] (R : k[X]) (hR : R.coeff 0 ≠ 0) (M i : ℕ) (hi : i < M + 1) :
    PowerSeries.coeff i (PowerSeries.X * (((PowerSeries.trunc (M+1) (R : PowerSeries k)).derivative : k[X]) : PowerSeries k) *
      (((PowerSeries.trunc (M+1) (R : PowerSeries k)) : k[X]) : PowerSeries k)⁻¹) =
    PowerSeries.coeff i (PowerSeries.X * ((R.derivative : k[X]) : PowerSeries k) * ((R : k[X]) : PowerSeries k)⁻¹) := by
  set r : k[X] := PowerSeries.trunc (M+1) (R : PowerSeries k) with hr
  have hdvd : X ^ (M+1) ∣ r - R := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [hr, PowerSeries.coeff_trunc, hd]
  obtain ⟨q, hq⟩ := hdvd
  have hq' : r = R + X ^ (M+1) * q := by rw [← hq]; ring
  have hu' : X * derivative r = X * derivative R + X ^ (M+1) * (C ((M:k)+1) * q + X * derivative q) := by
    rw [hq']; simp [derivative_mul]; ring
  have hr0 : PowerSeries.constantCoeff (r : PowerSeries k) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; simpa [hr, PowerSeries.coeff_trunc] using hR
  have hR0 : PowerSeries.constantCoeff (R : PowerSeries k) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact hR
  have h1 := PowerSeries.mul_inv_cancel _ hR0
  have h2 := PowerSeries.mul_inv_cancel _ hr0
  have hqs : (r : PowerSeries k) = (R : PowerSeries k) + PowerSeries.X ^ (M+1) * (q : PowerSeries k) := by
    rw [hq']; push_cast; rfl
  have hus : PowerSeries.X * ((derivative r : k[X]) : PowerSeries k) = PowerSeries.X * ((derivative R : k[X]) : PowerSeries k) + PowerSeries.X ^ (M+1) * (((C ((M:k)+1) * q + X * derivative q : k[X])) : PowerSeries k) := by
    have := congrArg (fun p : k[X] => (p : PowerSeries k)) hu'
    simpa using this
  set u : PowerSeries k := (((C ((M:k)+1) * q + X * derivative q : k[X])) : PowerSeries k)
  have key : PowerSeries.X * ((derivative r : k[X]) : PowerSeries k) * (r : PowerSeries k)⁻¹ -
      PowerSeries.X * ((derivative R : k[X]) : PowerSeries k) * (R : PowerSeries k)⁻¹ =
      PowerSeries.X ^ (M+1) * ((u * (R : PowerSeries k) - PowerSeries.X * ((derivative R : k[X]) : PowerSeries k) * (q : PowerSeries k)) * (r : PowerSeries k)⁻¹ * (R : PowerSeries k)⁻¹) := by
    linear_combination ((R : PowerSeries k) * (r : PowerSeries k)⁻¹ * (R : PowerSeries k)⁻¹) * hus
      - (PowerSeries.X * ((derivative R : k[X]) : PowerSeries k) * (r : PowerSeries k)⁻¹ * (R : PowerSeries k)⁻¹) * hqs
      - (PowerSeries.X * ((derivative r : k[X]) : PowerSeries k) * (r : PowerSeries k)⁻¹) * h1
      + (PowerSeries.X * ((derivative R : k[X]) : PowerSeries k) * (R : PowerSeries k)⁻¹) * h2
  have := congrArg (PowerSeries.coeff i) key
  rw [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at this
  exact sub_eq_zero.mp this

theorem zmod2_monic (f : Polynomial (ZMod 2)) (hf : f ≠ 0) : f.Monic := by
  have h : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact this _ h

open Polynomial in
theorem traceSum (f : (ZMod 2)[X]) (hf : Irreducible f) (i : ℕ) :
    haveI := Fact.mk hf
    algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))
        (Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ i)) =
      ((f.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).roots.map fun y => y ^ i).sum := by
  haveI := Fact.mk hf
  have hf0 : f ≠ 0 := hf.ne_zero
  have hmon := zmod2_monic f hf0
  let pb := AdjoinRoot.powerBasis hf0
  haveI : Module.Finite (ZMod 2) (AdjoinRoot f) := pb.finite
  rw [trace_eq_sum_embeddings (AlgebraicClosure (ZMod 2))]
  classical
  have hmin : minpoly (ZMod 2) pb.gen = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic hmon hf0
  have hsep : f.Separable := by
    rw [← hmin]; exact Algebra.IsSeparable.isSeparable (ZMod 2) pb.gen
  rw [Fintype.sum_equiv pb.liftEquiv' _ (fun y => (y : AlgebraicClosure (ZMod 2)) ^ i)
    (fun σ => by rw [map_pow, PowerBasis.liftEquiv'_apply_coe]; rfl)]
  rw [Finset.sum_mem_multiset _ _ (fun y => y ^ i) (fun x => rfl), Finset.sum_eq_multiset_sum,
    Multiset.toFinset_val, Multiset.dedup_eq_self.mpr, hmin]
  rw [hmin]; exact nodup_roots ((separable_map _).mpr hsep)

theorem T_eq (f : Polynomial (ZMod 2)) (hf : Irreducible f) :
    haveI := Fact.mk hf
    PowerSeries.mk (fun i => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ i)) *
      ((f.reverse : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) =
    (f.natDegree : PowerSeries (ZMod 2)) * ((f.reverse : Polynomial (ZMod 2)) : PowerSeries (ZMod 2))
      - PowerSeries.X * ((f.reverse.derivative : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
  haveI := Fact.mk hf
  have hf0 : f ≠ 0 := hf.ne_zero
  have hmon := zmod2_monic f hf0
  set φ := algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) with hφ
  set S := (f.map φ).roots with hS
  have hinj : Function.Injective φ := φ.injective
  apply PowerSeries.map_injective φ hinj
  have hcoe : ∀ p : Polynomial (ZMod 2), PowerSeries.map φ (p : PowerSeries (ZMod 2)) =
      ((p.map φ : Polynomial (AlgebraicClosure (ZMod 2))) : PowerSeries (AlgebraicClosure (ZMod 2))) := by
    intro p; ext n; simp [PowerSeries.coeff_map]
  have hrev : f.reverse.map φ = (f.map φ).reverse := by
    ext n; simp [Polynomial.coeff_reverse, Polynomial.natDegree_map_eq_of_injective hinj]
  have hcard : S.card = (f.map φ).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hfac : (S.map fun a => Polynomial.X - Polynomial.C a).prod = f.map φ :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hmon.map φ) hcard
  have hG : PowerSeries.map φ (PowerSeries.mk (fun i => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ i))) =
      (S.map fun θ => PowerSeries.mk fun i => θ ^ i).sum := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, traceSum f hf n, map_multiset_sum, Multiset.map_map]
    simp only [Function.comp_def, PowerSeries.coeff_mk]
    rfl
  have hA := lemA S
  rw [← lemB S, hfac, ← hrev, hcard, Polynomial.natDegree_map_eq_of_injective hinj] at hA
  rw [map_mul, map_sub, map_mul, map_mul, hG, map_natCast, hcoe, hcoe, PowerSeries.map_X,
    ← Polynomial.derivative_map]
  exact hA
end W222

theorem OMA.solution : type_of% @OMA.S_mo_43826.main := by
  intro a f hf
  haveI := Fact.mk hf
  have hf0 : f ≠ 0 := hf.ne_zero
  have hmon := W222.zmod2_monic f hf0
  have hR0 : f.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reverse, hmon.leadingCoeff]; exact one_ne_zero
  have hT := W222.T_eq f hf
  have hR0' : PowerSeries.constantCoeff ((f.reverse : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe]; exact hR0
  rw [← PowerSeries.eq_mul_inv_iff_mul_eq hR0'] at hT
  have hT2 : PowerSeries.mk (fun i => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.root f ^ i)) =
      PowerSeries.C (f.natDegree : ZMod 2) - PowerSeries.X * ((f.reverse.derivative : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) * ((f.reverse : Polynomial (ZMod 2)) : PowerSeries (ZMod 2))⁻¹ := by
    rw [hT, sub_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hR0', mul_one, map_natCast]
  unfold OMA.S_mo_43826.traceFromReciprocal
  simp only
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [LinearMap.map_smul_of_tower, smul_eq_mul, map_sub,
    W222.lemT _ hR0 _ _ hi]
  congr 1
  have := congrArg (PowerSeries.coeff i) hT2
  rw [PowerSeries.coeff_mk, map_sub] at this
  exact this
