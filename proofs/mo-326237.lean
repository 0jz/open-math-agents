import OMAStatements.S_mo_326237
import Mathlib

namespace OMA.W237

theorem aux {F K : Type} [Field F] [Field K] [Algebra F K]
    (hsq : ∀ x : K, ∃ y : K, y * y = x)
    (hne : ∃ x : K, x ∉ Set.range (algebraMap F K)) :
    ¬ ∃ s : Set K, AlgebraicIndependent F ((↑) : s → K) ∧ IntermediateField.adjoin F s = ⊤ := by
  rintro ⟨s, hs, htop⟩
  rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · obtain ⟨x, hx⟩ := hne
    apply hx
    rw [← IntermediateField.mem_bot, ← IntermediateField.adjoin_empty, ← he, htop]
    trivial
  · obtain ⟨y, hy⟩ := hsq x
    have hr : Set.range ((↑) : s → K) = s := Subtype.range_coe
    have hmem : ∀ z : K, z ∈ IntermediateField.adjoin F (Set.range ((↑) : s → K)) := by
      intro z; rw [hr, htop]; trivial
    let e := hs.aevalEquivField
    let i : s := ⟨x, hx⟩
    have hX : e (algebraMap (MvPolynomial s F) (FractionRing (MvPolynomial s F)) (MvPolynomial.X i)) = ⟨x, hmem x⟩ := by
      apply Subtype.ext
      rw [hs.aevalEquivField_algebraMap_apply_coe]
      simp [i]
    let z := e.symm ⟨y, hmem y⟩
    have hz : z * z = algebraMap (MvPolynomial s F) (FractionRing (MvPolynomial s F)) (MvPolynomial.X i) := by
      apply e.injective
      rw [map_mul, hX]
      simp only [z, AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      simpa using hy
    have hint : IsIntegral (MvPolynomial s F) z := by
      apply IsIntegral.of_pow (n := 2) (by norm_num)
      rw [pow_two, hz]
      exact isIntegral_algebraMap
    obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    have hpp : p * p = MvPolynomial.X i := by
      apply IsFractionRing.injective (MvPolynomial s F) (FractionRing (MvPolynomial s F))
      rw [map_mul, hp, hz]
    have hprime : Prime (MvPolynomial.X i : MvPolynomial s F) := MvPolynomial.X_prime
    rcases hprime.irreducible.isUnit_or_isUnit hpp.symm with h | h
    · exact hprime.not_isUnit (hpp ▸ h.mul h)
    · exact hprime.not_isUnit (hpp ▸ h.mul h)

theorem germ_sq (x : (Filter.hyperfilter ℕ : Filter ℕ).Germ ℂ) :
    ∃ y : (Filter.hyperfilter ℕ : Filter ℕ).Germ ℂ, y * y = x := by
  induction x using Filter.Germ.inductionOn with
  | _ f =>
    choose g hg using fun n => IsAlgClosed.exists_eq_mul_self (f n)
    refine ⟨(g : (Filter.hyperfilter ℕ : Filter ℕ).Germ ℂ), ?_⟩
    rw [← Filter.Germ.coe_mul]
    apply Filter.Germ.coe_eq.2
    exact Filter.Eventually.of_forall (fun n => (hg n).symm)

end OMA.W237

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326237.main) := by
  intro H
  have H1 := H ℂ ℕ (Filter.hyperfilter ℕ)
  unfold OMA.S_mo_326237.IsPurelyTranscendental at H1
  let _ := (OMA.S_mo_326237.diag ℂ (Filter.hyperfilter ℕ)).toAlgebra
  refine OMA.W237.aux OMA.W237.germ_sq ?_ H1
  refine ⟨((fun n : ℕ => (n : ℂ)) : (Filter.hyperfilter ℕ : Filter ℕ).Germ ℂ), ?_⟩
  rintro ⟨a, ha⟩
  have h2 : (fun _ : ℕ => a) =ᶠ[(Filter.hyperfilter ℕ : Filter ℕ)] (fun n : ℕ => (n : ℂ)) :=
    Filter.Germ.coe_eq.1 ha
  have hfin : {n : ℕ | a = (n : ℂ)}.Finite := by
    apply Set.Subsingleton.finite
    intro m hm n hn
    have : (m : ℂ) = n := hm.symm.trans hn
    exact_mod_cast this
  exact Filter.notMem_hyperfilter_of_finite hfin h2
