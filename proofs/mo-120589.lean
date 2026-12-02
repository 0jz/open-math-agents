import OMAStatements.S_mo_120589
import Mathlib
open Polynomial

private lemma boundVal (f g a b : ℤ[X]) (c : ℤ) (hc : c ≠ 0) (h : a*f+b*g = C c) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite := by
  apply (Set.finite_Iic c.natAbs).subset
  rintro p ⟨hp,n,hf,hg⟩
  have he := congrArg (eval n) h
  simp only [eval_add, eval_mul, eval_C] at he
  have hd : (p : ℤ) ∣ c := he ▸ dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)

private lemma clearQ (p : ℚ[X]) : ∃ (a : ℤ[X]) (d : ℤ), d ≠ 0 ∧ a.map (Int.castRingHom ℚ) = C (d : ℚ) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,d,hd,ha⟩ := hp
    obtain ⟨b,e,he,hb⟩ := hq
    refine ⟨C e*a+C d*b,d*e,mul_ne_zero hd he,?_⟩
    simp [ha,hb,Int.cast_mul]; ring
  | monomial n r =>
    refine ⟨monomial n r.num,r.den,by exact_mod_cast r.den_nz,?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    change (r.num : ℚ) = (r.den : ℚ) * r
    have H := Rat.num_div_den r
    field_simp at H
    linear_combination H

private lemma copQ (f g : ℤ[X]) (hf : Irreducible f) (hg : Irreducible g) (hn : ¬ Associated f g) (hdeg : f.natDegree ≠ 0) : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  have hp : f.IsPrimitive := hf.isPrimitive hdeg
  have hi : Irreducible (f.map (Int.castRingHom ℚ)) := hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  apply IsRelPrime.isCoprime
  apply hi.isRelPrime_iff_not_dvd.mpr
  intro h
  apply hn
  apply hf.associated_of_dvd hg
  exact hp.dvd_of_fraction_map_dvd_fraction_map h

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hn
  by_cases h : f.natDegree = 0
  · apply boundVal f g 1 0 (f.coeff 0) _ _
    · intro hz; exact hf.ne_zero (by simpa [hz] using eq_C_of_natDegree_eq_zero h)
    · simpa using eq_C_of_natDegree_eq_zero h
  obtain ⟨a,b,hab⟩ := copQ f g hf hg hn h
  obtain ⟨u,d,hd,hu⟩ := clearQ a
  obtain ⟨v,e,he,hv⟩ := clearQ b
  apply boundVal f g (C e*u) (C d*v) (d*e) (mul_ne_zero hd he)
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp [hu,hv]; linear_combination (d : ℚ[X]) * (e : ℚ[X]) * hab
