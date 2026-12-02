import OMAStatements.S_mo_120589
import Mathlib

namespace OMA.S_mo_120589

open Polynomial

private lemma isPrimitive_of_irreducible_pos_deg {f : ℤ[X]} (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  rintro r ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with hcu | hqu
  · exact Polynomial.isUnit_C.mp hcu
  · exfalso
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hq
      exact hf.ne_zero hq
    have hdegq : q.natDegree = f.natDegree := by
      rw [hq, Polynomial.natDegree_C_mul hr0]
    have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
    omega

private lemma C_dvd_of_forall_coeff_dvd {f : ℤ[X]} {r : ℤ} (h : ∀ k, r ∣ f.coeff k) :
    C r ∣ f := by
  refine ⟨∑ k ∈ f.support, C (f.coeff k / r) * X ^ k, ?_⟩
  ext k
  simp only [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · exact (Int.mul_ediv_cancel' (h k)).symm
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]

theorem solution_aux : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hna
  by_cases hf0 : f.natDegree = 0
  · have hfc : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    have hc_ne : f.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hfc
      exact hf.ne_zero hfc
    have hpos : 0 < (f.coeff 0).natAbs := Int.natAbs_pos.mpr hc_ne
    refine (Set.finite_Iic (f.coeff 0).natAbs).subset fun p hp => ?_
    rcases hp with ⟨_, n, hfn, _⟩
    rw [hfc, Polynomial.eval_C] at hfn
    have hdvd : p ∣ (f.coeff 0).natAbs := Int.ofNat_dvd_left.mp hfn
    exact Nat.le_of_dvd hpos hdvd
  · by_cases hg0 : g.natDegree = 0
    · have hgc : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
      have hc_ne : g.coeff 0 ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hgc
        exact hg.ne_zero hgc
      have hpos : 0 < (g.coeff 0).natAbs := Int.natAbs_pos.mpr hc_ne
      refine (Set.finite_Iic (g.coeff 0).natAbs).subset fun p hp => ?_
      rcases hp with ⟨_, n, _, hgn⟩
      rw [hgc, Polynomial.eval_C] at hgn
      have hdvd : p ∣ (g.coeff 0).natAbs := Int.ofNat_dvd_left.mp hgn
      exact Nat.le_of_dvd hpos hdvd
    · have hfprim : f.IsPrimitive := isPrimitive_of_irreducible_pos_deg hf (Nat.pos_of_ne_zero hf0)
      have hgprim : g.IsPrimitive := isPrimitive_of_irreducible_pos_deg hg (Nat.pos_of_ne_zero hg0)
      let iQ : ℤ →+* ℚ := algebraMap ℤ ℚ
      let fQ : ℚ[X] := f.map iQ
      let gQ : ℚ[X] := g.map iQ
      have hfQ : Irreducible fQ :=
        (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hfprim).mp hf
      have hgQ : Irreducible gQ :=
        (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hgprim).mp hg
      have hcop : IsCoprime fQ gQ := by
        by_contra hnc
        have hdvd : fQ ∣ gQ := not_not.mp (hfQ.coprime_iff_not_dvd.not.mp hnc)
        obtain ⟨qpoly, hqpoly⟩ := hdvd
        have hq_unit : IsUnit qpoly := (hgQ.isUnit_or_isUnit hqpoly).resolve_left hfQ.not_isUnit
        obtain ⟨q, _, hq_eq⟩ := Polynomial.isUnit_iff.mp hq_unit
        rw [← hq_eq] at hqpoly
        have hrelQ : (C (q.den : ℚ)) * gQ = (C (q.num : ℚ)) * fQ := by
          rw [hqpoly, ← mul_assoc, mul_comm (C (q.den : ℚ)) fQ, mul_assoc, ← map_mul,
            mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num, mul_comm]
        have hrelZ : C (q.den : ℤ) * g = C q.num * f := by
          apply Polynomial.map_injective iQ (FaithfulSMul.algebraMap_injective ℤ ℚ)
          simpa [fQ, gQ, iQ] using hrelQ
        have hden_dvd_f : ∀ k, (q.den : ℤ) ∣ f.coeff k := fun k => by
          have hk : (q.den : ℤ) * g.coeff k = q.num * f.coeff k := by
            have := congrArg (fun p : ℤ[X] => p.coeff k) hrelZ
            simpa [Polynomial.coeff_C_mul] using this
          have hcop_q : IsCoprime (q.den : ℤ) q.num := by
            rw [Int.isCoprime_iff_gcd_eq_one]
            simpa [Int.gcd, Nat.Coprime, Nat.gcd_comm] using q.reduced
          exact hcop_q.dvd_of_dvd_mul_left ⟨g.coeff k, hk.symm⟩
        have hden_unit : IsUnit (q.den : ℤ) :=
          (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hfprim) (q.den : ℤ)
            (C_dvd_of_forall_coeff_dvd hden_dvd_f)
        have hden1 : q.den = 1 := by
          rcases Int.isUnit_iff.mp hden_unit with h1 | hm1
          · omega
          · omega
        have hnum_dvd_g : ∀ k, q.num ∣ g.coeff k := fun k => by
          have hk : g.coeff k = q.num * f.coeff k := by
            have := congrArg (fun p : ℤ[X] => p.coeff k) hrelZ
            simpa [hden1, Polynomial.coeff_C_mul] using this
          exact ⟨f.coeff k, hk⟩
        have hnum_unit : IsUnit q.num :=
          (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hgprim) q.num
            (C_dvd_of_forall_coeff_dvd hnum_dvd_g)
        have hgf : g = C q.num * f := by
          simpa [hden1] using hrelZ
        apply hna
        exact ⟨(Polynomial.isUnit_C.mpr hnum_unit).unit, by rw [hgf, mul_comm]; rfl⟩
      obtain ⟨uQ, vQ, huvQ⟩ := hcop
      let D : ℕ := (∏ k ∈ uQ.support, (uQ.coeff k).den) * (∏ k ∈ vQ.support, (vQ.coeff k).den)
      have hDpos : 0 < D := by
        refine mul_pos ?_ ?_
        · exact Finset.prod_pos fun k _ => (uQ.coeff k).pos
        · exact Finset.prod_pos fun k _ => (vQ.coeff k).pos
      let scalePoly : ℚ[X] → ℤ[X] := fun pQ =>
        ∑ k ∈ pQ.support, C ((pQ.coeff k).num * ((D / (pQ.coeff k).den : ℕ) : ℤ)) * X ^ k
      have hscale : ∀ pQ : ℚ[X], (∀ k ∈ pQ.support, (pQ.coeff k).den ∣ D) →
          (scalePoly pQ).map iQ = C (D : ℚ) * pQ := by
        intro pQ hdvd
        ext k
        simp only [scalePoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        split_ifs with hk
        · have hdk : (pQ.coeff k).den ∣ D := hdvd k hk
          have hcast : ((D / (pQ.coeff k).den : ℕ) : ℚ) * ((pQ.coeff k).den : ℚ) = (D : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdk
          have hmul : (D : ℚ) * pQ.coeff k =
              ((pQ.coeff k).num : ℚ) * ((D / (pQ.coeff k).den : ℕ) : ℚ) := by
            rw [← hcast, mul_assoc, mul_comm ((pQ.coeff k).den : ℚ) (pQ.coeff k),
              Rat.mul_den_eq_num, mul_comm]
          simp only [iQ, eq_intCast, Int.cast_mul, Int.cast_natCast]
          exact hmul.symm
        · have h0 : pQ.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
          rw [h0, mul_zero]
      have hu_dvd : ∀ k ∈ uQ.support, (uQ.coeff k).den ∣ D := fun k hk =>
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j => (uQ.coeff j).den) hk) _
      have hv_dvd : ∀ k ∈ vQ.support, (vQ.coeff k).den ∣ D := fun k hk =>
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (vQ.coeff j).den) hk) _
      let u : ℤ[X] := scalePoly uQ
      let v : ℤ[X] := scalePoly vQ
      have hbez : u * f + v * g = C (D : ℤ) := by
        apply Polynomial.map_injective iQ (FaithfulSMul.algebraMap_injective ℤ ℚ)
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
        dsimp only [u, v]
        rw [hscale uQ hu_dvd, hscale vQ hv_dvd]
        have hiD : iQ (D : ℤ) = (D : ℚ) := by simp [iQ]
        rw [hiD]
        change C (D : ℚ) * uQ * fQ + C (D : ℚ) * vQ * gQ = C (D : ℚ)
        calc C (D : ℚ) * uQ * fQ + C (D : ℚ) * vQ * gQ
            = C (D : ℚ) * (uQ * fQ + vQ * gQ) := by ring
          _ = C (D : ℚ) * 1 := by rw [huvQ]
          _ = C (D : ℚ) := mul_one _
      refine (Set.finite_Iic D).subset fun p hp => ?_
      rcases hp with ⟨_, n, hfn, hgn⟩
      have hev : u.eval n * f.eval n + v.eval n * g.eval n = (D : ℤ) := by
        have := congrArg (Polynomial.eval n) hbez
        simpa using this
      have hdvdZ : (p : ℤ) ∣ (D : ℤ) := by
        rw [← hev]
        exact dvd_add (dvd_mul_of_dvd_right hfn _) (dvd_mul_of_dvd_right hgn _)
      have hdvdN : p ∣ D := Int.ofNat_dvd.mp hdvdZ
      exact Nat.le_of_dvd hDpos hdvdN

end OMA.S_mo_120589

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := OMA.S_mo_120589.solution_aux
