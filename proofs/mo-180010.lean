import OMAStatements.S_mo_180010
import Mathlib

noncomputable def cexF : Fin 1 → MvPolynomial (Fin 1) ℂ := fun _ => (MvPolynomial.X 0 - 1) ^ 2

def cexP : Fin 1 → ℂ := fun _ => 1

theorem cex_zeroLocus : MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range cexF)) = {cexP} := by
  rw [MvPolynomial.zeroLocus_span]
  ext x
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · intro hx
    have h0 := hx 0
    simp only [cexF, map_pow, map_sub, MvPolynomial.aeval_X, map_one] at h0
    have h1 : x 0 - 1 = 0 := by simpa using h0
    funext i
    rw [Subsingleton.elim i 0]
    exact sub_eq_zero.mp h1
  · rintro rfl i
    simp [cexF, cexP]

theorem cex_torus : OMA.S_mo_180010.torusPart (Ideal.span (Set.range cexF)) = {cexP} := by
  unfold OMA.S_mo_180010.torusPart
  rw [cex_zeroLocus]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · exact fun hx => hx.1
  · rintro rfl
    exact ⟨rfl, fun j => one_ne_zero⟩

theorem cex_jac : OMA.S_mo_180010.jacobian cexF cexP = 0 := by
  ext i j
  simp [OMA.S_mo_180010.jacobian, cexF, cexP, Derivation.leibniz_pow]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180010.main) := by
  intro h
  have hrad : (Ideal.span (Set.range cexF)).radical = MvPolynomial.vanishingIdeal ℂ {cexP} := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), cex_zeroLocus]
  obtain ⟨p, hp, hdim⟩ := h 1 1 cexF _ rfl (by rw [hrad]; infer_instance)
    (by rw [cex_torus]; exact Set.singleton_nonempty _)
  rw [cex_torus] at hp hdim
  have hp' : p = cexP := hp
  rw [hp', cex_jac, Matrix.rank_zero] at hdim
  have hfield : IsField (MvPolynomial (Fin 1) ℂ ⧸
      MvPolynomial.vanishingIdeal ℂ ({cexP} : Set (Fin 1 → ℂ))) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance
  rw [ringKrullDim_eq_zero_of_isField hfield] at hdim
  simp at hdim
