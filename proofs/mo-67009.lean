import OMAStatements.S_mo_67009

open OMA.S_mo_67009

theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hcard
  let π : MonoidAlgebra k G →+* QuotAlg ρ := (annEnd ρ).ringCon.mk'
  let ε : MonoidAlgebra k G →ₐ[k] k := MonoidAlgebra.lift k k G (1 : G →* k)
  let sumG : MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g (1 : k)
  let e : MonoidAlgebra k G := (Fintype.card G : k)⁻¹ • sumG
  have hε_sumG : ε sumG = (Fintype.card G : k) := by
    simp [ε, sumG, map_sum]
  have hε_e : ε e = 1 := by
    simp [e, map_smul, hε_sumG, inv_mul_cancel₀ hcard]
  have hmul_sumG : ∀ x : G, MonoidAlgebra.single x (1 : k) * sumG = sumG := by
    intro x
    dsimp only [sumG]
    rw [Finset.mul_sum]
    calc ∑ g : G, MonoidAlgebra.single x (1 : k) * MonoidAlgebra.single g (1 : k)
        = ∑ g : G, MonoidAlgebra.single (x * g) (1 : k) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          simp [MonoidAlgebra.single_mul_single]
      _ = ∑ g : G, MonoidAlgebra.single g (1 : k) :=
          Equiv.sum_comp (Equiv.mulLeft x) (fun g => MonoidAlgebra.single g (1 : k))
  have hsumG_mul : ∀ x : G, sumG * MonoidAlgebra.single x (1 : k) = sumG := by
    intro x
    dsimp only [sumG]
    rw [Finset.sum_mul]
    calc ∑ g : G, MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single x (1 : k)
        = ∑ g : G, MonoidAlgebra.single (g * x) (1 : k) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          simp [MonoidAlgebra.single_mul_single]
      _ = ∑ g : G, MonoidAlgebra.single g (1 : k) :=
          Equiv.sum_comp (Equiv.mulRight x) (fun g => MonoidAlgebra.single g (1 : k))
  have hmul_e : ∀ h : MonoidAlgebra k G, h * e = (ε h) • e := by
    intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => rw [add_mul, map_add, add_smul, ih₁, ih₂]
    | single x c =>
      have hsc : MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : k) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, smul_mul_assoc, show MonoidAlgebra.single x (1 : k) * e = e by
        dsimp only [e]
        rw [mul_smul_comm, hmul_sumG]]
      simp [ε]
  have he_mul : ∀ h : MonoidAlgebra k G, e * h = (ε h) • e := by
    intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => rw [mul_add, map_add, add_smul, ih₁, ih₂]
    | single x c =>
      have hsc : MonoidAlgebra.single x c = c • MonoidAlgebra.single x (1 : k) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, mul_smul_comm, show e * MonoidAlgebra.single x (1 : k) = e by
        dsimp only [e]
        rw [smul_mul_assoc, hsumG_mul]]
      simp [ε]
  have hε_act : ∀ h : MonoidAlgebra k G,
      MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = (ε h) • LinearMap.id := by
    intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
    | single g c =>
      simp only [endActionAlgHom, ε, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
        OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
        LinearMap.smul_apply, smul_eq_mul, mul_one]
      congr 1
      ext v
      simp [conjLinearMap]
  have hlift : ∀ h₁ h₂ : MonoidAlgebra k G,
      π h₁ = π h₂ → endActionAlgHom ρ h₁ = endActionAlgHom ρ h₂ := by
    intro h₁ h₂ hh
    have hrel : (annEnd ρ).ringCon h₁ h₂ := Quotient.exact hh
    have hmem : h₁ - h₂ ∈ annEnd ρ := ((annEnd ρ).rel_iff h₁ h₂).mp hrel
    rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
    exact sub_eq_zero.mp (by simpa [map_sub] using hmem)
  let L : TwoSidedIdeal (QuotAlg ρ) :=
    TwoSidedIdeal.mk' {x : QuotAlg ρ | ∃ c : k, x = π (c • e)}
      ⟨0, by simp⟩
      (by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by rw [← map_add, add_smul]⟩)
      (by
        rintro _ ⟨c, rfl⟩
        exact ⟨-c, by rw [← map_neg, neg_smul]⟩)
      (by
        rintro x _ ⟨c, rfl⟩
        obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
        refine ⟨c * ε h, ?_⟩
        rw [← map_mul, mul_smul_comm, hmul_e, smul_smul])
      (by
        rintro _ y ⟨c, rfl⟩
        obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
        refine ⟨c * ε h, ?_⟩
        rw [← map_mul, smul_mul_assoc, he_mul, smul_smul])
  refine ⟨L, ?_⟩
  rw [isCompl_iff, disjoint_iff_inf_le, codisjoint_iff_le_sup]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [TwoSidedIdeal.mem_inf] at hx
    obtain ⟨⟨c, hc⟩, hxI⟩ := hx
    rw [sub_zero] at hc
    subst hc
    have hzero : MulOpposite.unop (endActionAlgHom ρ (c • e)) LinearMap.id = 0 := by
      have hxI' : ∀ h : MonoidAlgebra k G, π h = π (c • e) - 0 →
          MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = 0 := hxI
      exact hxI' (c • e) (sub_zero _).symm
    rw [hε_act, map_smul, hε_e, smul_eq_mul, mul_one, smul_eq_zero] at hzero
    rw [TwoSidedIdeal.mem_bot]
    rcases hzero with rfl | hid
    · simp
    · have hker : c • e ∈ annEnd ρ := by
        rw [annEnd, TwoSidedIdeal.mem_ker]
        apply MulOpposite.unop_injective
        ext f v
        have hv : v = 0 := by simpa using LinearMap.congr_fun hid v
        have hf : f = 0 := by
          ext w
          have hw : w = 0 := by simpa using LinearMap.congr_fun hid w
          simp [hw]
        simp [hf, hv]
      have hrel : (annEnd ρ).ringCon (c • e) 0 := ((annEnd ρ).rel_iff _ _).mpr (by simpa using hker)
      exact (Quotient.sound hrel).trans (map_zero π)
  · intro x _
    obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
    have hL : π ((ε h) • e) ∈ L := ⟨ε h, sub_zero _⟩
    have hI : π (h - (ε h) • e) ∈ annI ρ := by
      intro h' hh'
      rw [sub_zero] at hh'
      have heq := hlift h' (h - (ε h) • e) hh'
      rw [heq, hε_act, map_sub, map_smul, hε_e, smul_eq_mul, mul_one, sub_self, zero_smul]
    have hsum : π h = π ((ε h) • e) + π (h - (ε h) • e) := by
      rw [← map_add, add_sub_cancel]
    rw [hsum]
    exact (L ⊔ annI ρ).add_mem (le_sup_left (a := L) (b := annI ρ) hL)
      (le_sup_right (a := L) (b := annI ρ) hI)
