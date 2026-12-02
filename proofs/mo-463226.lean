import OMAStatements.S_mo_463226

open OMA.S_mo_463226

theorem OMA.solution : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfi
  let G := FreeGroup (Fin k)
  let H := Multiplicative (Fin a → ℤ)
  let ψ : G →* H := FreeGroup.lift fun _ => Multiplicative.ofAdd fun _ => (1 : ℤ)
  let σ : MulAut (G × H) :=
    { toFun := fun p => (p.1, p.2 * ψ p.1)
      invFun := fun p => (p.1, p.2 * (ψ p.1)⁻¹)
      left_inv := fun p => Prod.ext rfl (by dsimp only; rw [mul_assoc, mul_inv_cancel, mul_one])
      right_inv := fun p => Prod.ext rfl (by dsimp only; rw [mul_assoc, inv_mul_cancel, mul_one])
      map_mul' := fun p q =>
        Prod.ext rfl (by simp only [Prod.snd_mul, Prod.fst_mul, map_mul]; rw [mul_mul_mul_comm]) }
  have hσ_pow : ∀ (n : ℕ) (g : G) (z : H), (σ ^ n) (g, z) = (g, z * (ψ g) ^ n) := by
    intro n g z
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih]
      simp only [σ, MulEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [mul_assoc, ← pow_succ]
  let conjRange : Subgroup (MulAut (G × H)) := (MulAut.conj : G × H →* MulAut (G × H)).range
  have hconjNormal : conjRange.Normal := by
    refine ⟨fun α hα β => ?_⟩
    obtain ⟨x, rfl⟩ := hα
    refine ⟨β x, ?_⟩
    ext1 y
    simp [MulAut.mul_apply, MulAut.conj_apply]
  have hInn : Inn (G × H) ≤ conjRange :=
    Subgroup.normalClosure_le_normal fun _ hx => hx
  let S := outProd G H
  have : Finite (Out (G × H) ⧸ S) := Subgroup.finite_quotient_of_finiteIndex
  let q : Out (G × H) := QuotientGroup.mk' (Inn (G × H)) σ
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => ((q ^ n : Out (G × H)) : Out (G × H) ⧸ S))
  have hex : ∃ n : ℕ, 0 < n ∧ q ^ n ∈ S := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmem := QuotientGroup.eq.mp heq
      have hpow : (q ^ i)⁻¹ * q ^ j = q ^ (j - i) := by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rwa [hpow] at hmem
    · refine ⟨i - j, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmem := QuotientGroup.eq.mp heq.symm
      have hpow : (q ^ j)⁻¹ * q ^ i = q ^ (i - j) := by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rwa [hpow] at hmem
  obtain ⟨n, hn, hqn⟩ := hex
  rw [show q ^ n = QuotientGroup.mk' (Inn (G × H)) (σ ^ n) from (map_pow _ _ _).symm] at hqn
  obtain ⟨p, ⟨⟨α, β⟩, rfl⟩, hp⟩ := hqn
  have hquot : QuotientGroup.mk' (Inn (G × H)) ((σ ^ n) * (prodAut G H (α, β))⁻¹) = 1 := by
    rw [map_mul, map_inv, hp, mul_inv_cancel]
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hquot
  obtain ⟨⟨h, w⟩, hconj⟩ := hInn hquot
  have hσ_eq : σ ^ n = MulAut.conj (h, w) * prodAut G H (α, β) := by
    rw [hconj]
    group
  let g₀ : G := FreeGroup.of ⟨0, hk⟩
  have hprod_snd : (prodAut G H (α, β) (g₀, (1 : H))).2 = 1 := by
    change (α g₀, β (1 : H)).2 = 1
    simp
  have h0 := congrArg (fun (f : MulAut (G × H)) => (f (g₀, (1 : H))).2) hσ_eq
  rw [hσ_pow n g₀ 1, one_mul] at h0
  simp only [MulAut.mul_apply, MulAut.conj_apply, Prod.snd_mul, Prod.snd_inv,
    hprod_snd, mul_one, mul_inv_cancel] at h0
  have hval : ((Multiplicative.toAdd ((ψ g₀) ^ n)) ⟨0, ha⟩) = 0 := by
    rw [h0]
    rfl
  have hψg₀ : ψ g₀ = Multiplicative.ofAdd (fun _ => (1 : ℤ)) := by
    dsimp only [ψ, g₀]
    rw [FreeGroup.lift_apply_of]
  rw [hψg₀, ← ofAdd_nsmul, toAdd_ofAdd] at hval
  simp only [Pi.smul_apply, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hval
  omega
