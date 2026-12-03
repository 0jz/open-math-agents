import OMAStatements.S_mo_466954
import Mathlib

theorem OMA.W272.unit3 [Fact (Nat.Prime 3)] (z : ℤ_[3]) : IsUnit (z ^ 2 + 1) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  rw [map_add, map_pow, map_one]
  generalize PadicInt.toZMod z = t
  decide +revert

theorem OMA.W272.key [Fact (Nat.Prime 3)] (L : Type) [Field L] [Algebra ℚ_[3] L] (a b : L)
    (ha : a ^ 2 = 3) (hb : b ^ 2 = -3) : ¬ OMA.S_mo_466954.IsTotallyRamified 3 L := by
  unfold OMA.S_mo_466954.IsTotallyRamified
  let _ : Algebra ℤ_[3] L := ((algebraMap ℚ_[3] L).comp (algebraMap ℤ_[3] ℚ_[3])).toAlgebra
  rintro ⟨P, hP, hs⟩
  have h3 : (3 : L) ≠ 0 := by
    have : (algebraMap ℚ_[3] L) 3 ≠ 0 := by
      rw [Ne, map_eq_zero]; norm_num
    intro h0; exact this (by rw [map_ofNat]; exact h0)
  have ha0 : a ≠ 0 := by
    rintro rfl; apply h3; rw [← ha]; ring
  have hi : (b / a) ^ 2 + 1 = 0 := by
    rw [div_pow, ha, hb]; field_simp; ring
  have hint : b / a ∈ integralClosure ℤ_[3] L := by
    refine ⟨Polynomial.X ^ 2 + 1, by monicity!, ?_⟩
    simp [hi]
  set ι : integralClosure ℤ_[3] L := ⟨b / a, hint⟩ with hι
  obtain ⟨z, hz⟩ := hs ι
  have hmem : algebraMap ℤ_[3] (integralClosure ℤ_[3] L) (z ^ 2 + 1) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_one, map_add, map_pow, map_one]
    have hz' : Ideal.Quotient.mk P (algebraMap ℤ_[3] (integralClosure ℤ_[3] L) z)
        = Ideal.Quotient.mk P ι := hz
    rw [hz', ← map_pow, ← map_one (Ideal.Quotient.mk P), ← map_add, Ideal.Quotient.eq_zero_iff_mem]
    convert P.zero_mem
    exact Subtype.ext hi
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ((OMA.W272.unit3 z).map _))

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466954.main) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 := h 3 2 le_rfl
  set f : ℚ_[3][X] := X ^ (2 * 2) - C (((3 : ℕ) : ℚ_[3]) ^ (2 * (2 - 1))) with hf
  have hsp := Polynomial.SplittingField.splits f
  have hf0 : f.map (algebraMap ℚ_[3] f.SplittingField) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero]
    intro h0
    have hm : f.Monic := by rw [hf]; exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    exact hm.ne_zero h0
  have e1 : f.map (algebraMap ℚ_[3] f.SplittingField) =
      (X ^ 2 - C 3) * (X ^ 2 + C 3) := by
    simp [hf]
    rw [map_ofNat]; ring
  have s1 : Splits (X ^ 2 - C (3 : f.SplittingField)) :=
    hsp.of_dvd hf0 ⟨_, e1⟩
  have s2 : Splits (X ^ 2 + C (3 : f.SplittingField)) :=
    hsp.of_dvd hf0 ⟨X ^ 2 - C 3, by rw [e1]; ring⟩
  obtain ⟨a, ha⟩ := s1.exists_eval_eq_zero (by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  obtain ⟨b, hb⟩ := s2.exists_eval_eq_zero (by
    rw [show (X ^ 2 + C (3 : f.SplittingField)) = X ^ 2 - C (-3) by simp,
      Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  refine OMA.W272.key f.SplittingField a b ?_ ?_ h3
  · simpa [sub_eq_zero] using ha
  · simp at hb; linear_combination hb
