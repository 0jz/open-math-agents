import OMAStatements.S_mo_270401
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270401.main) := by
  intro h
  obtain ⟨r, hr, ⟨e⟩⟩ := h 1 1 rfl
  have hinj : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  -- the right side is the zero ring
  have hsub : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) ((1 : MvPolynomial (Fin 2) ℚ) * 1)}) := by
    rw [Ideal.Quotient.subsingleton_iff]
    simp
  -- the left side is not
  have hnu : ¬ IsUnit (MvPolynomial.map (algebraMap ℚ ℝ) r) := by
    intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    obtain ⟨c, hc, hrc⟩ := hu
    have h0 : c = algebraMap ℚ ℝ (MvPolynomial.coeff 0 r) := by
      have := congrArg (MvPolynomial.coeff 0) hrc
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C] at this
      simpa using this.symm
    have hr' : r = MvPolynomial.C (MvPolynomial.coeff 0 r) := by
      apply MvPolynomial.map_injective _ hinj
      rw [hrc, MvPolynomial.map_C, h0]
    apply hr.not_isUnit
    rw [hr']
    refine MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr ⟨_, ?_, rfl⟩
    rw [isUnit_iff_ne_zero]
    intro hz
    rw [hz, map_zero] at h0
    exact hc.ne_zero h0
  have hnt : Nontrivial (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) r}) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    exact hnu
  obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
  exact hxy (e.injective (Subsingleton.elim _ _))
