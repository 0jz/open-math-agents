import OMAStatements.S_mo_57324
import Mathlib

namespace OMA.W243

universe u

open OMA.S_mo_57324 in
theorem valUnique {F : Type u} [Field F] {n d : MvPolynomial (Fin 6) F}
    {x : Fin 6 → AlgebraicClosure F} {z z' : AlgebraicClosure F} (hd : d ≠ 0)
    (h : hasValue n d x z) (h' : hasValue n d x z') : z = z' := by
  obtain ⟨p, q, h1, h2, h3⟩ := h
  obtain ⟨p', q', h1', h2', h3'⟩ := h'
  have e : p * q' * d = p' * q * d := by linear_combination q' * (-h1) + q * h1'
  have e2 : p * q' = p' * q := mul_right_cancel₀ hd e
  have e3 := congrArg (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x) e2
  rw [map_mul, map_mul, h3, h3'] at e3
  have e4 : (z - z') * ((MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x) q *
      (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x) q') = 0 := by
    linear_combination e3
  rcases mul_eq_zero.mp e4 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero h2 h2')

open OMA.S_mo_57324 in
theorem valInv {F : Type u} [Field F] {n d : MvPolynomial (Fin 6) F}
    {x : Fin 6 → AlgebraicClosure F} {z : AlgebraicClosure F} (g : Equiv.Perm (Fin 6))
    (hd : d ≠ 0) (hg : fixesFraction n d g)
    (h : hasValue n d (fun j => x (g j)) z) : hasValue n d x z := by
  obtain ⟨p, q, h1, h2, h3⟩ := h
  have hinj : Function.Injective (MvPolynomial.rename (R := F) (fun i => g i)) :=
    MvPolynomial.rename_injective _ g.injective
  have hrd : MvPolynomial.rename (fun i => g i) d ≠ 0 := by
    intro h0; apply hd; apply hinj; rw [h0, map_zero]
  have e : MvPolynomial.rename (fun i => g i) n * MvPolynomial.rename (fun i => g i) q
      = MvPolynomial.rename (fun i => g i) p * MvPolynomial.rename (fun i => g i) d := by
    rw [← map_mul, ← map_mul, h1]
  have hg' : MvPolynomial.rename (fun i => g i) n * d = n * MvPolynomial.rename (fun i => g i) d := hg
  refine ⟨MvPolynomial.rename (fun i => g i) p, MvPolynomial.rename (fun i => g i) q, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hrd
    linear_combination (-(MvPolynomial.rename (fun i => g i) q)) * hg' + d * e
  · have : (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x)
        (MvPolynomial.rename (fun i => g i) q)
        = (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) (fun j => x (g j))) q := by
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]; rfl
    rw [this]; exact h2
  · have hq : (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x)
        (MvPolynomial.rename (fun i => g i) q)
        = (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) (fun j => x (g j))) q := by
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]; rfl
    have hp : (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x)
        (MvPolynomial.rename (fun i => g i) p)
        = (MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) (fun j => x (g j))) p := by
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]; rfl
    rw [hq, hp]; exact h3

open OMA.S_mo_57324 in
theorem rp_eval {K : Type u} [Field K] (c : K) (a : Fin 6 → K) (v : K) :
    (rootPoly c a).eval v = c * ∏ i : Fin 6, (v - a i) := by
  simp [rootPoly, Polynomial.eval_prod]

open OMA.S_mo_57324 in
theorem aux.{v} : ¬ ∃ (F : Type v) (hF : Field F), @hasInvolution F hF := by
  rintro ⟨F, hF, hinv⟩
  obtain ⟨n, d, H, r, T, hd, hfix, _, htrans, _, _, hT⟩ := hinv
  set ι := algebraMap F (AlgebraicClosure F) with hι
  let a0 : Fin 6 → F := fun j => if j = 0 then 1 else 0
  let aK : Fin 6 → AlgebraicClosure F := fun j => if j = 0 then 1 else 0
  let P0 : Polynomial F := rootPoly 1 a0
  have hmon : P0.Monic := by
    simp only [P0, rootPoly, map_one, one_mul]
    exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hdeg : P0.natDegree = 6 := by
    simp only [P0, rootPoly, map_one, one_mul]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have hmap : P0.map ι = rootPoly (ι P0.leadingCoeff) aK := by
    rw [hmon.leadingCoeff]
    simp only [P0, rootPoly, map_one, one_mul, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [a0, aK]
    split_ifs <;> simp
  obtain ⟨hdeg1, hTT, hroots⟩ := hT P0 hdeg
  obtain ⟨b, hb, hb2⟩ := hroots aK hmap
  have hbc : ∀ i, b i = b 0 := by
    intro i
    obtain ⟨h, hh⟩ := htrans ((r i)⁻¹ 0) ((r 0)⁻¹ 0)
    refine valUnique hd ?_ (hb 0)
    apply valInv (h : Equiv.Perm (Fin 6)) hd ((hfix h).mp h.2)
    have : (fun j => (fun j => aK ((r 0) j)) ((h : Equiv.Perm (Fin 6)) j))
        = (fun j => aK ((r i) j)) := by
      funext j
      simp only [aK]
      have : (r 0) ((h : Equiv.Perm (Fin 6)) j) = 0 ↔ (r i) j = 0 := by
        constructor
        · intro e
          have e1 : (h : Equiv.Perm (Fin 6)) j = (r 0)⁻¹ 0 := by
            have := congrArg (fun y => (r 0)⁻¹ y) e; simpa using this
          rw [← hh] at e1
          have e2 := (h : Equiv.Perm (Fin 6)).injective e1
          rw [e2]; simp
        · intro e
          have e1 : j = (r i)⁻¹ 0 := by
            have := congrArg (fun y => (r i)⁻¹ y) e; simpa using this
          rw [e1, hh]; simp
      simp only [this]
    rw [this]
    exact hb i
  have hb3 : (T P0).map ι = rootPoly (ι (T P0).leadingCoeff) (fun _ => b 0) := by
    rw [hb2]; congr 1; funext i; exact hbc i
  obtain ⟨_, _, hroots2⟩ := hT (T P0) hdeg1
  obtain ⟨b', hb', hb2'⟩ := hroots2 (fun _ => b 0) hb3
  have hbc' : ∀ i, b' i = b' 0 := fun i => valUnique hd (hb' i) (hb' 0)
  rw [hTT, hmap] at hb2'
  have hlc : ι P0.leadingCoeff ≠ 0 := by
    rw [hmon.leadingCoeff, map_one]; exact one_ne_zero
  have ev0 := congrArg (Polynomial.eval 0) hb2'
  have ev1 := congrArg (Polynomial.eval 1) hb2'
  rw [rp_eval, rp_eval] at ev0 ev1
  have z0 : ∏ i : Fin 6, ((0 : AlgebraicClosure F) - aK i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [aK])
  have z1 : ∏ i : Fin 6, ((1 : AlgebraicClosure F) - aK i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [aK])
  rw [z0, mul_zero] at ev0
  rw [z1, mul_zero] at ev1
  have p0 := (mul_eq_zero.mp ev0.symm).resolve_left hlc
  have p1 := (mul_eq_zero.mp ev1.symm).resolve_left hlc
  rw [Finset.prod_eq_zero_iff] at p0 p1
  obtain ⟨i0, _, e0⟩ := p0
  obtain ⟨i1, _, e1⟩ := p1
  rw [hbc' i0] at e0
  rw [hbc' i1] at e1
  have : (0 : AlgebraicClosure F) = 1 := by rw [sub_eq_zero.mp e0, sub_eq_zero.mp e1]
  exact zero_ne_one this

end OMA.W243

theorem OMA.solution : type_of% @OMA.S_mo_57324.main := OMA.W243.aux
