import OMAStatements.S_mo_195212

open OMA.S_mo_195212

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  let f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
    MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C a)
  let f' : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
      MvPolynomial ResidueField ResidueField :=
    MvPolynomial.aeval (fun a => MvPolynomial.X a - MvPolynomial.C a)
  have hcomp : f'.comp f = AlgHom.id ResidueField _ := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [f, f']
  refine ⟨f, Function.LeftInverse.injective (g := f') fun p => AlgHom.congr_fun hcomp p, ?_⟩
  intro A _ _ _ g ⟨h, hh⟩
  have hg_surj : Function.Surjective g := by
    intro a
    refine ⟨MvPolynomial.coeff 0 (h (MvPolynomial.X a)), ?_⟩
    have h1 := congrArg (MvPolynomial.coeff 0) (hh (MvPolynomial.X a))
    simp only [MvPolynomial.coeff_map, MvPolynomial.map_X, f, MvPolynomial.aeval_X,
      MvPolynomial.coeff_add] at h1
    simpa using h1
  have hft : Algebra.FiniteType (ZMod 2) ResidueField :=
    Algebra.FiniteType.of_surjective g hg_surj
  have hfin : Module.Finite (ZMod 2) ResidueField :=
    Algebra.IsIntegral.finite
  have hfinite : Finite ResidueField := Module.finite_of_finite (ZMod 2)
  have : Fintype ResidueField := Fintype.ofFinite ResidueField
  let q : Polynomial ResidueField := ∏ x : ResidueField, (Polynomial.X - Polynomial.C x)
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
  have hq_natDeg : q.natDegree = Fintype.card ResidueField := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]
    simp
  have hcard : 2 ≤ Fintype.card ResidueField := Fintype.one_lt_card
  have hq_deg_pos : (0 : WithBot ℕ) < q.degree := by
    rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_natDeg]
    exact_mod_cast (by omega : 0 < Fintype.card ResidueField)
  have hp_deg : (q + 1).degree ≠ 0 := by
    have h1 : (1 : Polynomial ResidueField).degree < q.degree := by
      simpa using hq_deg_pos
    rw [Polynomial.degree_add_eq_left_of_degree_lt h1]
    exact ne_of_gt hq_deg_pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (q + 1) hp_deg
  have heval : (q + 1).eval r = 1 := by
    simp only [Polynomial.eval_add, Polynomial.eval_one, q, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r), zero_add]
  rw [Polynomial.IsRoot.def, heval] at hr
  exact one_ne_zero hr
