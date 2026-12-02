import OMAStatements.S_mo_336313
import Mathlib

namespace OMA.S_mo_336313

open scoped Cardinal

private lemma card_padic_le_continuum (p : ℕ) [Fact p.Prime] :
    #(Padic p) ≤ 𝔠 := by
  have hsurj : Function.Surjective (CauSeq.Completion.mk : CauSeq ℚ (padicNorm p) → Padic p) :=
    Quot.mk_surjective
  have hinj : Function.Injective (fun f : CauSeq ℚ (padicNorm p) => (f : ℕ → ℚ)) := by
    intro f g h
    exact Subtype.ext h
  have hrat : #ℚ = ℵ₀ := Cardinal.mk_denumerable ℚ
  calc
    #(Padic p) ≤ #(CauSeq ℚ (padicNorm p)) := Cardinal.mk_le_of_surjective hsurj
    _ ≤ #(ℕ → ℚ) := Cardinal.mk_le_of_injective hinj
    _ = (#ℚ) ^ (#ℕ) := by simp
    _ = ℵ₀ ^ ℵ₀ := by rw [hrat, Cardinal.mk_nat]
    _ = 𝔠 := Cardinal.aleph0_power_aleph0

private lemma continuum_le_card_trbasis_complex {t : Set ℂ}
    (ht : IsTranscendenceBasis ℚ ((↑) : t → ℂ)) :
    𝔠 ≤ #t := by
  by_contra hlt
  have hlt' : #t < 𝔠 := lt_of_not_ge hlt
  let R := Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ))
  have hrat : #ℚ = ℵ₀ := Cardinal.mk_denumerable ℚ
  have hR_le : #R ≤ max #t ℵ₀ := by
    let ev : MvPolynomial t ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval (R := ℚ) ((↑) : t → ℂ)
    have hrange : ev.range = R := MvPolynomial.aeval_range ((↑) : t → ℂ)
    have hsurj : Function.Surjective
        (fun f : MvPolynomial t ℚ => (⟨ev f, by rw [← hrange]; exact ⟨f, rfl⟩⟩ : R)) := by
      rintro ⟨x, hx⟩
      rw [← hrange] at hx
      obtain ⟨f, rfl⟩ := hx
      exact ⟨f, rfl⟩
    have hmv_eq : #(MvPolynomial t ℚ) = #((t →₀ ℕ) →₀ ℚ) :=
      (AddMonoidAlgebra.coeffEquiv : MvPolynomial t ℚ ≃ ((t →₀ ℕ) →₀ ℚ)).cardinal_eq
    have hmv : #(MvPolynomial t ℚ) ≤ max #t ℵ₀ := by
      rw [hmv_eq]
      rcases isEmpty_or_nonempty t with hE | hNE
      · have hcard : #(t →₀ ℕ) = 1 := Cardinal.mk_eq_one (t →₀ ℕ)
        rw [Cardinal.mk_finsupp_of_infinite', hcard, hrat,
          max_eq_right (le_of_lt Cardinal.one_lt_aleph0)]
        exact le_max_right _ _
      · rw [Cardinal.mk_finsupp_of_infinite', Cardinal.mk_finsupp_nat, hrat]
        simp
    exact le_trans (Cardinal.mk_le_of_surjective hsurj) hmv
  have hR_inf : Infinite R :=
    Infinite.of_injective (algebraMap ℚ R) (algebraMap ℚ R).injective
  have hPoly_le : #(Polynomial R) ≤ max #t ℵ₀ := by
    have heq : #(Polynomial R) = #(ℕ →₀ R) :=
      ((Polynomial.toFinsuppIso R).toEquiv.trans AddMonoidAlgebra.coeffEquiv).cardinal_eq
    rw [heq, Cardinal.mk_finsupp_of_infinite' ℕ R, Cardinal.mk_nat]
    exact max_le (le_max_right _ _) hR_le
  have halg : Algebra.IsAlgebraic R ℂ := ht.isAlgebraic
  have hcov : (Set.univ : Set ℂ) ⊆
      ⋃ P : {P : Polynomial R // P ≠ 0}, {z : ℂ | Polynomial.aeval z P.1 = 0} := by
    intro z _
    obtain ⟨P, hP0, hPz⟩ := halg.isAlgebraic z
    exact Set.mem_iUnion.2 ⟨⟨P, hP0⟩, hPz⟩
  have hfin : ∀ P : {P : Polynomial R // P ≠ 0},
      #({z : ℂ | Polynomial.aeval z P.1 = 0} : Set ℂ) ≤ ℵ₀ := by
    intro ⟨P, hP0⟩
    have hmap0 : P.map (algebraMap R ℂ) ≠ 0 := by
      intro h0
      apply hP0
      exact Polynomial.map_injective (algebraMap R ℂ) Subtype.val_injective (by simpa using h0)
    have hsub : {z : ℂ | Polynomial.aeval z P = 0} ⊆
        ((P.map (algebraMap R ℂ)).roots.toFinset : Set ℂ) := by
      intro z hz
      rw [Set.mem_ofPred_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap0]
      exact hz
    have hfinite : ({z : ℂ | Polynomial.aeval z P = 0} : Set ℂ).Finite :=
      (Finset.finite_toSet _).subset hsub
    have : Finite ({z : ℂ | Polynomial.aeval z P = 0} : Set ℂ) := hfinite.to_subtype
    exact le_of_lt (Cardinal.lt_aleph0_of_finite _)
  have hC_le : #ℂ ≤ max #t ℵ₀ := by
    calc
      #ℂ = #(Set.univ : Set ℂ) := Cardinal.mk_univ.symm
      _ ≤ #(⋃ P : {P : Polynomial R // P ≠ 0}, {z : ℂ | Polynomial.aeval z P.1 = 0}) :=
        Cardinal.mk_le_mk_of_subset hcov
      _ ≤ Cardinal.sum (fun P : {P : Polynomial R // P ≠ 0} =>
            #({z : ℂ | Polynomial.aeval z P.1 = 0} : Set ℂ)) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : {P : Polynomial R // P ≠ 0} => (ℵ₀ : Cardinal.{0})) :=
        Cardinal.sum_le_sum _ _ hfin
      _ = #({P : Polynomial R // P ≠ 0}) * ℵ₀ := by simp [Cardinal.sum_const]
      _ ≤ #(Polynomial R) * ℵ₀ :=
        mul_le_mul_of_nonneg_right (Cardinal.mk_subtype_le _) bot_le
      _ ≤ max #t ℵ₀ * ℵ₀ := mul_le_mul_of_nonneg_right hPoly_le bot_le
      _ = max #t ℵ₀ := Cardinal.mul_eq_left (le_max_right _ _) (le_max_right _ _) Cardinal.aleph0_ne_zero
  have hmax_lt : max #t ℵ₀ < 𝔠 := max_lt hlt' Cardinal.aleph0_lt_continuum
  rw [Cardinal.mk_complex] at hC_le
  exact not_le_of_gt hmax_lt hC_le

private lemma exists_ringHom_padic_complex (p : ℕ) [Fact p.Prime] :
    Nonempty (Padic p →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (Padic p)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hs_le_t : #s ≤ #t := by
    have hs_le : #s ≤ #(Padic p) := Cardinal.mk_subtype_le s
    exact le_trans (le_trans hs_le (card_padic_le_continuum p)) (continuum_le_card_trbasis_complex ht)
  obtain ⟨e⟩ := (Cardinal.le_def s t).1 hs_le_t
  have hind_t : AlgebraicIndependent ℚ (fun x : s => (e x : ℂ)) :=
    ht.1.comp e e.injective
  let R := Algebra.adjoin ℚ (Set.range ((↑) : s → Padic p))
  have hrange : (MvPolynomial.aeval (R := ℚ) ((↑) : s → Padic p)).range = R :=
    MvPolynomial.aeval_range ((↑) : s → Padic p)
  let eqR : MvPolynomial s ℚ ≃ₐ[ℚ] R :=
    (AlgEquiv.ofInjective (MvPolynomial.aeval (R := ℚ) ((↑) : s → Padic p)) hs.1).trans
      (Subalgebra.equivOfEq _ _ hrange)
  let phiC : R →+* ℂ :=
    (MvPolynomial.aeval (R := ℚ) (fun x : s => (e x : ℂ))).toRingHom.comp eqR.symm.toRingHom
  have hphi_inj : Function.Injective phiC := fun x y h =>
    eqR.symm.injective (hind_t h)
  let _ : Algebra R ℂ := phiC.toAlgebra
  have _ : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).2 hphi_inj
  have _ : Algebra.IsAlgebraic R (Padic p) := hs.isAlgebraic
  let liftHom : Padic p →ₐ[R] ℂ := IsAlgClosed.lift
  exact ⟨liftHom.toRingHom⟩

private noncomputable def stdRep (p : ℕ) [Fact p.Prime] (σ : Padic p →+* ℂ) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (g.1.map σ)
  map_one' := by
    ext v i
    simp [Matrix.SpecialLinearGroup.coe_one, Matrix.map_one]
  map_mul' g h := by
    ext v i
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, Matrix.toLin'_mul]

private theorem w_main : ∀ (p : ℕ) [Fact p.Prime],
    ∃ ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) (Padic p)) (Fin 2 → ℂ),
      ρ.IsIrreducible := by
  intro p _
  obtain ⟨σ⟩ := exists_ringHom_padic_complex p
  refine ⟨stdRep p σ, ?_⟩
  let g12 : Matrix.SpecialLinearGroup (Fin 2) (Padic p) :=
    Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1
  let g21 : Matrix.SpecialLinearGroup (Fin 2) (Padic p) :=
    Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) 1
  have hg12_act : ∀ v : Fin 2 → ℂ, stdRep p σ g12 v - v = ![v 1, 0] := by
    intro v
    ext i
    fin_cases i <;> simp [stdRep, g12, Matrix.SpecialLinearGroup.transvection, Matrix.transvection]
  have hg21_act : ∀ v : Fin 2 → ℂ, stdRep p σ g21 v - v = ![0, v 0] := by
    intro v
    ext i
    fin_cases i <;> simp [stdRep, g21, Matrix.SpecialLinearGroup.transvection, Matrix.transvection]
  have _ : Nontrivial (Subrepresentation (stdRep p σ)) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have hmem : (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ (⊤ : Subrepresentation (stdRep p σ)).toSubmodule :=
      trivial
    rw [← h] at hmem
    have h0 : (![(1 : ℂ), 0] : Fin 2 → ℂ) = 0 := (Submodule.mem_bot ℂ).1 hmem
    have := congrFun h0 0
    norm_num at this
  refine ⟨fun W => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ v : Fin 2 → ℂ, v ∈ W.toSubmodule ∧ v ≠ 0 := by
      by_contra hall
      apply hbot
      ext v
      exact ⟨fun hv => by_contra fun hv0 => hall ⟨v, hv, hv0⟩,
        fun hv => by rw [(Submodule.mem_bot ℂ).1 hv]; exact W.toSubmodule.zero_mem⟩
    obtain ⟨v, hvW, hv0⟩ := hex
    have hsub12 : (![v 1, 0] : Fin 2 → ℂ) ∈ W.toSubmodule := by
      rw [← hg12_act v]
      exact W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g12 hvW) hvW
    have hsub21 : (![0, v 0] : Fin 2 → ℂ) ∈ W.toSubmodule := by
      rw [← hg21_act v]
      exact W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g21 hvW) hvW
    have hbasis : (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ W.toSubmodule ∧
        (![0, (1 : ℂ)] : Fin 2 → ℂ) ∈ W.toSubmodule := by
      by_cases hv1 : v 1 ≠ 0
      · have he0 : (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ W.toSubmodule := by
          have := W.toSubmodule.smul_mem (v 1)⁻¹ hsub12
          convert this using 1
          ext i; fin_cases i <;> simp [hv1]
        have he1 : (![0, (1 : ℂ)] : Fin 2 → ℂ) ∈ W.toSubmodule := by
          have := W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g21 he0) he0
          rwa [hg21_act] at this
        exact ⟨he0, he1⟩
      · have hv1' : v 1 = 0 := not_ne_iff.1 hv1
        have hv0' : v 0 ≠ 0 := by
          intro h0
          apply hv0
          ext i; fin_cases i <;> simp [h0, hv1']
        have he1 : (![0, (1 : ℂ)] : Fin 2 → ℂ) ∈ W.toSubmodule := by
          have := W.toSubmodule.smul_mem (v 0)⁻¹ hsub21
          convert this using 1
          ext i; fin_cases i <;> simp [hv0']
        have he0 : (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ W.toSubmodule := by
          have := W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g12 he1) he1
          rwa [hg12_act] at this
        exact ⟨he0, he1⟩
    ext u
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hu : u = u 0 • ![(1 : ℂ), 0] + u 1 • ![0, (1 : ℂ)] := by
      ext i; fin_cases i <;> simp
    rw [hu]
    exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem (u 0) hbasis.1)
      (W.toSubmodule.smul_mem (u 1) hbasis.2)

end OMA.S_mo_336313

theorem OMA.solution : type_of% @OMA.S_mo_336313.main := OMA.S_mo_336313.w_main
