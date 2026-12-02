import OMAStatements.S_mo_304199

theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ _ V p ℓ hp hcop hℓV
  have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hp.ne_one (by simpa using hcop)
  let Q := R ⧸ V.toAddSubgroup
  let mk : R →+ Q := QuotientAddGroup.mk' V.toAddSubgroup
  have hkill : ∀ q : Q, ℓ • q = 0 := by
    intro q
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective V.toAddSubgroup q
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    change ℓ • r ∈ V
    rw [nsmul_eq_mul]
    exact V.mul_mem_right r hℓV
  have hkill_z : ∀ (q : Q) (z : ℤ), z • q = (z % (ℓ : ℤ)).toNat • q := by
    intro q z
    have hdiv : z = (ℓ : ℤ) * (z / (ℓ : ℤ)) + z % (ℓ : ℤ) := (Int.mul_ediv_add_emod z ℓ).symm
    have hrem_nn : 0 ≤ z % (ℓ : ℤ) := Int.emod_nonneg z (by omega)
    have hkill_int : (ℓ : ℤ) • q = 0 := by
      simpa using hkill q
    calc z • q = ((ℓ : ℤ) * (z / (ℓ : ℤ)) + z % (ℓ : ℤ)) • q := by rw [← hdiv]
      _ = ((ℓ : ℤ) * (z / (ℓ : ℤ))) • q + (z % (ℓ : ℤ)) • q := add_zsmul _ _ _
      _ = (z / (ℓ : ℤ)) • ((ℓ : ℤ) • q) + (z % (ℓ : ℤ)) • q := by rw [mul_comm, mul_zsmul]
      _ = (z % (ℓ : ℤ)) • q := by rw [hkill_int, smul_zero, zero_add]
      _ = ((z % (ℓ : ℤ)).toNat : ℤ) • q := by rw [Int.toNat_of_nonneg hrem_nn]
      _ = (z % (ℓ : ℤ)).toNat • q := natCast_zsmul _ _
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := R)
  let φ : (s → Fin ℓ) → Q := fun f => ∑ x : s, (f x : ℕ) • mk x.1
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective V.toAddSubgroup q
    have hr : r ∈ Submodule.span ℤ (s : Set R) := by
      rw [hs]
      trivial
    obtain ⟨c, _, hcr⟩ := Submodule.mem_span_finset.mp hr
    let f : s → Fin ℓ := fun x =>
      ⟨(c x.1 % (ℓ : ℤ)).toNat, by
        have hlt : c x.1 % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos _ (by omega)
        have hnn : 0 ≤ c x.1 % (ℓ : ℤ) := Int.emod_nonneg _ (by omega)
        omega⟩
    refine ⟨f, ?_⟩
    dsimp only [φ, f]
    rw [← hcr, map_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, hkill_z]
  have hfinQ : Finite Q := Finite.of_surjective φ hφ_surj
  have hidx_eq : V.toAddSubgroup.index = Nat.card Q := rfl
  rw [hidx_eq]
  refine ⟨Nat.card_pos.ne', ?_⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have : Fintype Q := Fintype.ofFinite Q
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  have hp_dvd_ℓ : p ∣ ℓ := by
    rw [← hq]
    exact addOrderOf_dvd_of_nsmul_eq_zero (hkill q)
  exact (hp.coprime_iff_not_dvd.mp hcop) hp_dvd_ℓ
