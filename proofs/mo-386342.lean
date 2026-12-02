import OMAStatements.S_mo_386342

open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386342.main) := by
  have hzmod3_sq : ∀ v : (ZMod 3)ˣ, v ^ 2 = 1 := by decide
  intro hmain
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : HenselianLocalRing ℤ_[3] :=
    ⟨fun f hf a₀ h₁ h₂ => HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _)⟩
  have h2unit : IsUnit (2 : ℤ_[3]) := by
    by_contra h
    rw [PadicInt.not_isUnit_iff] at h
    have hdvd : ((3 : ℕ) : ℤ) ∣ (2 : ℤ) :=
      (PadicInt.norm_int_lt_one_iff_dvd 2).mp (by simpa using h)
    omega
  have h4unit : IsUnit (4 : ℤ_[3]) := by
    by_contra h
    rw [PadicInt.not_isUnit_iff] at h
    have hdvd : ((3 : ℕ) : ℤ) ∣ (4 : ℤ) :=
      (PadicInt.norm_int_lt_one_iff_dvd 4).mp (by simpa using h)
    omega
  have hbij := hmain ℤ_[3] 2 h2unit 1
  let φ := (OMA.S_mo_386342.milnorKMap (IsLocalRing.residue ℤ_[3]) 1).rTensor ℤ_[2]
  have hres_sq : ∀ u : (IsLocalRing.ResidueField ℤ_[3])ˣ, u ^ 2 = 1 := by
    intro u
    have hz := hzmod3_sq (Units.map PadicInt.residueField.toRingHom.toMonoidHom u)
    apply Units.ext
    apply PadicInt.residueField.injective
    simpa [map_pow, map_one] using congrArg Units.val hz
  have htarget_two : ∀ y : OMA.S_mo_386342.MilnorK (IsLocalRing.ResidueField ℤ_[3]) 1 ⊗[ℤ] ℤ_[2],
      (2 : ℤ) • y = 0 := by
    intro y
    refine TensorProduct.induction_on y (by simp) ?_ (fun a b ha hb => by simp [smul_add, ha, hb])
    intro m z
    rw [TensorProduct.smul_tmul']
    suffices hm : (2 : ℤ) • m = 0 by simp [hm]
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul]
    suffices ht : (2 : ℤ) • t = 0 by simp [ht]
    apply (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective
    rw [map_smul, map_zero]
    apply Additive.toMul.injective
    simpa [toMul_zsmul] using hres_sq ((PiTensorProduct.subsingletonEquiv (0 : Fin 1) t).toMul)
  have hbot : OMA.S_mo_386342.steinbergSubmodule ℤ_[3] 1 = ⊥ := by
    rw [OMA.S_mo_386342.steinbergSubmodule, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨_, i, h, -⟩
    omega
  let e : OMA.S_mo_386342.MilnorK ℤ_[3] 1 ≃ₗ[ℤ] Additive ℤ_[3]ˣ :=
    (Submodule.quotEquivOfEqBot _ hbot).trans (PiTensorProduct.subsingletonEquiv (0 : Fin 1))
  let u : ℤ_[3]ˣ := h4unit.unit
  let f : ℤ →ₗ[ℤ] Additive ℤ_[3]ˣ := LinearMap.toSpanSingleton ℤ _ (Additive.ofMul u)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have hpow : u ^ k = 1 := by simpa [f, toMul_zsmul] using congrArg Additive.toMul hk
    have hval : (u : ℤ_[3]) ^ k.natAbs = 1 := by
      rcases Int.natAbs_eq k with hpos | hneg
      · have hk1 : (u ^ k.natAbs : ℤ_[3]ˣ) = 1 := by
          rw [← zpow_natCast, ← hpos]
          exact hpow
        exact congrArg Units.val hk1
      · have hk1 : (u ^ k.natAbs : ℤ_[3]ˣ)⁻¹ = 1 := by
          rw [← zpow_natCast, ← zpow_neg, ← hneg]
          exact hpow
        exact congrArg Units.val (inv_eq_one.mp hk1)
    have hcast : ((4 ^ k.natAbs : ℕ) : ℤ_[3]) = ((1 : ℕ) : ℤ_[3]) := by
      simpa [u] using hval
    have hnat : 4 ^ k.natAbs = 1 := Nat.cast_injective hcast
    have hk0 : k.natAbs = 0 := by
      by_contra hne
      have : 1 < 4 ^ k.natAbs := one_lt_pow₀ (by norm_num) hne
      omega
    exact Int.natAbs_eq_zero.mp hk0
  have hrf_inj : Function.Injective (f.rTensor ℤ_[2]) :=
    Module.Flat.rTensor_preserves_injective_linearMap f hf_inj
  have hx0 : (2 : ℤ) ⊗ₜ[ℤ] (1 : ℤ_[2]) ≠ 0 := by
    intro hzero
    have := congrArg (TensorProduct.lid ℤ ℤ_[2]) hzero
    simp only [TensorProduct.lid_tmul, map_zero] at this
    exact absurd this (by norm_num)
  have hw0 : f.rTensor ℤ_[2] ((2 : ℤ) ⊗ₜ[ℤ] (1 : ℤ_[2])) ≠ 0 :=
    fun h => hx0 (hrf_inj (by simpa using h))
  let w : OMA.S_mo_386342.MilnorK ℤ_[3] 1 ⊗[ℤ] ℤ_[2] :=
    (e.symm.toLinearMap.rTensor ℤ_[2]) (Additive.ofMul u ⊗ₜ[ℤ] (1 : ℤ_[2]))
  have h2w : (2 : ℤ) • w ≠ 0 := by
    intro hzero
    apply hw0
    have hmap := congrArg (e.toLinearMap.rTensor ℤ_[2]) hzero
    simpa [w, f, ← LinearMap.comp_apply, TensorProduct.smul_tmul'] using hmap
  apply h2w
  apply hbij.1
  calc
    φ ((2 : ℤ) • w) = (2 : ℤ) • φ w := map_smul φ (2 : ℤ) w
    _ = 0 := htarget_two (φ w)
    _ = φ 0 := (map_zero φ).symm
