import OMAStatements.S_mo_436269
import Mathlib

open Module

private lemma trace_algEquiv_apply {P K : Type*} [Field P] [Field K] [Algebra P K]
    [FiniteDimensional P K] (e : K ≃ₐ[P] K) (a : K) :
    Algebra.trace P K (e a) = Algebra.trace P K a := by
  change LinearMap.trace P K (Algebra.lmul P K (e a)) =
    LinearMap.trace P K (Algebra.lmul P K a)
  have hconj : Algebra.lmul P K (e a) =
      e.toLinearEquiv.conj (Algebra.lmul P K a) := by
    ext x
    change e a * x = e (a * e.symm x)
    rw [map_mul, e.apply_symm_apply]
  rw [hconj, LinearMap.trace_conj']

private lemma exists_trace_ne_zero {P K : Type*} [Field P] [Field K] [Algebra P K]
    [FiniteDimensional P K] [Algebra.IsSeparable P K] :
    ∃ c : K, Algebra.trace P K c ≠ 0 := by
  by_contra h
  push Not at h
  exact Algebra.trace_ne_zero P K (LinearMap.ext h)

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hsemi htrans f h hf hh
  have : Fintype V := Fintype.ofFinite V
  have : FiniteDimensional P V := Module.Finite.of_finite
  have : FiniteDimensional K V := Module.Finite.of_finite
  have : Finite (Dual K V) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (Dual P V) := Finite.of_injective _ DFunLike.coe_injective
  have : Fintype (Dual K V) := Fintype.ofFinite _
  have : Fintype (Dual P V) := Fintype.ofFinite _
  let actV : MulAction G V := {
    smul := fun g v => ρ g v
    one_smul := fun v => by
      change ρ 1 v = v
      rw [map_one]
      rfl
    mul_smul := fun g₁ g₂ v => by
      change ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)
      rw [map_mul]
      rfl
  }
  let dualActionFun (g : G) (φ : Dual K V) : Dual K V := {
    toFun := fun v => σ g (φ (ρ g⁻¹ v))
    map_add' := fun u v => by simp
    map_smul' := fun a v => by
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [hsemi g⁻¹ a v, map_smul, smul_eq_mul, map_mul]
      have hinv : σ g (σ g⁻¹ a) = a := by
        change (σ g * σ g⁻¹) a = a
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [hinv]
  }
  let actD : MulAction G (Dual K V) := {
    smul := dualActionFun
    one_smul := fun φ => by
      ext v
      change σ 1 (φ (ρ 1⁻¹ v)) = φ v
      rw [inv_one, map_one, map_one]
      rfl
    mul_smul := fun g₁ g₂ φ => by
      ext v
      change σ (g₁ * g₂) (φ (ρ (g₁ * g₂)⁻¹ v)) = σ g₁ (σ g₂ (φ (ρ g₂⁻¹ (ρ g₁⁻¹ v))))
      rw [mul_inv_rev, map_mul, map_mul]
      rfl
  }
  obtain ⟨c₀, hc₀⟩ := exists_trace_ne_zero (P := P) (K := K)
  let trMap : Dual K V →ₗ[P] Dual P V := {
    toFun := fun φ => (Algebra.trace P K).comp (φ.restrictScalars P)
    map_add' := fun φ₁ φ₂ => by ext v; simp
    map_smul' := fun p φ => by
      ext v
      simp [Algebra.smul_def]
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  }
  have htr_inj : Function.Injective trMap := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    by_contra hne
    have hex : ∃ v : V, φ v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (LinearMap.ext hall)
    obtain ⟨v, hv⟩ := hex
    have h0 : trMap φ ((c₀ * (φ v)⁻¹) • v) = 0 := by rw [hφ]; rfl
    simp only [trMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, map_smul, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hv, mul_one] at h0
    exact hc₀ h0
  have hcard_dualK : Fintype.card (Dual K V) = Fintype.card V := by
    have h1 : Module.finrank K (Dual K V) = Module.finrank K V :=
      Subspace.dual_finrank_eq
    rw [Module.card_eq_pow_finrank (K := K) (V := Dual K V),
      Module.card_eq_pow_finrank (K := K) (V := V), h1]
  have hcard_dualP : Fintype.card (Dual P V) = Fintype.card V := by
    have h1 : Module.finrank P (Dual P V) = Module.finrank P V :=
      Subspace.dual_finrank_eq
    rw [Module.card_eq_pow_finrank (K := P) (V := Dual P V),
      Module.card_eq_pow_finrank (K := P) (V := V), h1]
  have htr_bij : Function.Bijective trMap :=
    (Fintype.bijective_iff_injective_and_card trMap).mpr
      ⟨htr_inj, hcard_dualK.trans hcard_dualP.symm⟩
  let trEquiv : Dual K V ≃ₗ[P] Dual P V := LinearEquiv.ofBijective trMap htr_bij
  have hfix_eq : ∀ g : G, Nat.card (@MulAction.fixedBy G V _ actV g) =
      Nat.card (@MulAction.fixedBy G (Dual K V) _ actD g) := by
    intro g
    let A : V →ₗ[P] V := (ρ g).toLinearMap - LinearMap.id
    have hV_set : (@MulAction.fixedBy G V _ actV g : Set V) = (LinearMap.ker A : Set V) := by
      ext v
      change ρ g v = v ↔ A v = 0
      simp [A, sub_eq_zero]
    have hD_set : trEquiv '' (@MulAction.fixedBy G (Dual K V) _ actD g : Set (Dual K V)) =
        (LinearMap.ker A.dualMap : Set (Dual P V)) := by
      ext ψ
      simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        have hφ' : dualActionFun g φ = φ := hφ
        ext v
        simp only [LinearMap.dualMap_apply, LinearMap.zero_apply, A, LinearMap.sub_apply,
          LinearEquiv.coe_coe, LinearMap.id_apply, map_sub, sub_eq_zero]
        have hstep : trEquiv (dualActionFun g φ) (ρ g v) = trEquiv φ (ρ g v) := by
          rw [hφ']
        have hlhs : trEquiv (dualActionFun g φ) (ρ g v) = trEquiv φ v := by
          change Algebra.trace P K (σ g (φ (ρ g⁻¹ (ρ g v)))) = Algebra.trace P K (φ v)
          have hgg : ρ g⁻¹ (ρ g v) = v := by
            change (ρ g⁻¹ * ρ g) v = v
            rw [← map_mul, inv_mul_cancel, map_one]
            rfl
          rw [hgg, trace_algEquiv_apply]
        exact (hlhs.symm.trans hstep).symm
      · intro hψ
        refine ⟨trEquiv.symm ψ, ?_, trEquiv.apply_symm_apply ψ⟩
        change dualActionFun g (trEquiv.symm ψ) = trEquiv.symm ψ
        apply trEquiv.injective
        rw [trEquiv.apply_symm_apply]
        ext v
        have hstep := congrArg (fun l : Dual P V => l (ρ g⁻¹ v)) hψ
        simp only [LinearMap.dualMap_apply, LinearMap.zero_apply, A, LinearMap.sub_apply,
          LinearEquiv.coe_coe, LinearMap.id_apply, map_sub, sub_eq_zero] at hstep
        have hgg : ρ g (ρ g⁻¹ v) = v := by
          change (ρ g * ρ g⁻¹) v = v
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
        rw [hgg] at hstep
        change Algebra.trace P K (σ g (trEquiv.symm ψ (ρ g⁻¹ v))) = ψ v
        rw [trace_algEquiv_apply]
        change trEquiv (trEquiv.symm ψ) (ρ g⁻¹ v) = ψ v
        rw [trEquiv.apply_symm_apply]
        exact hstep.symm
    have hker_ann : LinearMap.ker A.dualMap = (LinearMap.range A).dualAnnihilator := by
      ext ψ
      simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.mem_range]
      constructor
      · rintro hψ _ ⟨v, rfl⟩
        exact congrArg (fun l : Dual P V => l v) hψ
      · intro hψ
        ext v
        exact hψ (A v) ⟨v, rfl⟩
    have hfr1 := LinearMap.finrank_range_add_finrank_ker A
    have hfr2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range A)
    have hfr_eq : Module.finrank P (LinearMap.ker A) = Module.finrank P (LinearMap.ker A.dualMap) := by
      rw [hker_ann]
      omega
    have hcard1 : Nat.card (@MulAction.fixedBy G V _ actV g) = Nat.card (LinearMap.ker A) := by
      change Nat.card (@MulAction.fixedBy G V _ actV g : Set V) = Nat.card (LinearMap.ker A : Set V)
      rw [hV_set]
    have hcard2 : Nat.card (@MulAction.fixedBy G (Dual K V) _ actD g) =
        Nat.card (LinearMap.ker A.dualMap) := by
      have hinj_img := Nat.card_image_of_injective trEquiv.injective
        (@MulAction.fixedBy G (Dual K V) _ actD g : Set (Dual K V))
      rw [hD_set] at hinj_img
      exact hinj_img.symm
    have : Fintype (LinearMap.ker A) := Fintype.ofFinite _
    have : Fintype (LinearMap.ker A.dualMap) := Fintype.ofFinite _
    rw [hcard1, hcard2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := P) (V := LinearMap.ker A),
      Module.card_eq_pow_finrank (K := P) (V := LinearMap.ker A.dualMap), hfr_eq]
  classical
  have hburnV := @MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G V _ actV _ _ _
  have hburnD := @MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Dual K V) _ actD _ _ _
  have hsum_eq : (∑ g : G, Fintype.card (@MulAction.fixedBy G V _ actV g)) =
      ∑ g : G, Fintype.card (@MulAction.fixedBy G (Dual K V) _ actD g) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    simpa [Nat.card_eq_fintype_card] using hfix_eq g
  have horb_eq : Fintype.card (@MulAction.orbitRel.Quotient G V _ actV) =
      Fintype.card (@MulAction.orbitRel.Quotient G (Dual K V) _ actD) := by
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    have hmul : Fintype.card (@MulAction.orbitRel.Quotient G V _ actV) * Fintype.card G =
        Fintype.card (@MulAction.orbitRel.Quotient G (Dual K V) _ actD) * Fintype.card G := by
      rw [← hburnV, ← hburnD, hsum_eq]
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have horbV_le : Fintype.card (@MulAction.orbitRel.Quotient G V _ actV) ≤ 2 := by
    by_cases htriv : ∀ v : V, v = 0
    · exfalso
      apply hf
      ext v
      rw [htriv v, map_zero, LinearMap.zero_apply]
    · push Not at htriv
      obtain ⟨v₀, hv₀⟩ := htriv
      let sV := @MulAction.orbitRel G V _ actV
      let q0 : @MulAction.orbitRel.Quotient G V _ actV := Quotient.mk sV 0
      let q1 : @MulAction.orbitRel.Quotient G V _ actV := Quotient.mk sV v₀
      have huniv : (Finset.univ : Finset (@MulAction.orbitRel.Quotient G V _ actV)) ⊆ {q0, q1} := by
        intro q _
        refine Quotient.inductionOn q fun v => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hv : v = 0
        · left; subst hv; rfl
        · right
          obtain ⟨g, hg⟩ := htrans v₀ v hv₀ hv
          exact Quotient.sound (s := sV) (show ∃ g' : G, ρ g' v₀ = v from ⟨g, hg⟩)
      calc Fintype.card (@MulAction.orbitRel.Quotient G V _ actV)
          ≤ ({q0, q1} : Finset _).card := Finset.card_le_card huniv
        _ ≤ 2 := Finset.card_le_two
  let sD := @MulAction.orbitRel G (Dual K V) _ actD
  let q0 : @MulAction.orbitRel.Quotient G (Dual K V) _ actD := Quotient.mk sD 0
  let qf : @MulAction.orbitRel.Quotient G (Dual K V) _ actD := Quotient.mk sD f
  let qh : @MulAction.orbitRel.Quotient G (Dual K V) _ actD := Quotient.mk sD h
  have hq0f : q0 ≠ qf := by
    intro heq
    obtain ⟨g, hg⟩ := Quotient.exact (s := sD) heq.symm
    apply hf
    have hzero : dualActionFun g 0 = 0 := by ext v; simp [dualActionFun]
    exact (show dualActionFun g 0 = f from hg).symm.trans hzero
  have hq0h : q0 ≠ qh := by
    intro heq
    obtain ⟨g, hg⟩ := Quotient.exact (s := sD) heq.symm
    apply hh
    have hzero : dualActionFun g 0 = 0 := by ext v; simp [dualActionFun]
    exact (show dualActionFun g 0 = h from hg).symm.trans hzero
  have hqfh : qf = qh := by
    by_contra hne
    have h3 : ({q0, qf, qh} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
      simp [hq0f, hq0h]
    have hle := Finset.card_le_univ ({q0, qf, qh} : Finset _)
    omega
  obtain ⟨g, hg⟩ := Quotient.exact (s := sD) hqfh.symm
  refine ⟨g, fun v => ?_⟩
  exact congrArg (fun l : Dual K V => l v) (show dualActionFun g f = h from hg)
