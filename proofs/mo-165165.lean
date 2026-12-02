import OMAStatements.S_mo_165165

open MvPolynomial

lemma oma_harmonic_quadratic_fin_one (q : MvPolynomial (Fin 1) ℝ)
    (hq : q.IsHomogeneous 2) (hh : OMA.S_mo_165165.IsHarmonic q) : q = 0 := by
  classical
  unfold OMA.S_mo_165165.IsHarmonic at hh
  rw [Fin.sum_univ_one] at hh
  have hc := congrArg (MvPolynomial.coeff (0 : Fin 1 →₀ ℕ)) hh
  have hz : coeff (Finsupp.single (0 : Fin 1) 2) q = 0 := by
    norm_num [coeff_pderiv, ← Finsupp.single_add] at hc
    linarith
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero]
  by_contra hne
  have hm := hq.degree_eq_sum_deg_support (mem_support_iff.mpr hne)
  have hs : (∑ i ∈ m.support, m i) = m 0 := by
    rw [← Fin.sum_univ_one (fun i => m i)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  have hm' : m = Finsupp.single (0 : Fin 1) 2 := by
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [Finsupp.single_eq_same, ← hs, ← hm]
  exact hne (hm' ▸ hz)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165165.main) := by
  intro h
  obtain ⟨p, c, q, _, _, _, hh⟩ := h 1 1 (by omega) (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨hhom, hharm, heval⟩ := hh (⟨1, by omega⟩ : Fin (1 + 1))
  rw [oma_harmonic_quadratic_fin_one _ hhom hharm, map_zero] at heval
  exact zero_ne_one heval
