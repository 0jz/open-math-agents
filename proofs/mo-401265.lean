import OMAStatements.S_mo_401265

theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _ K x
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x) hp.out.pos
  refine ⟨a, ha, ?_⟩
  intro L
  rintro ⟨D, hD⟩
  let aL : L := ⟨a, IntermediateField.mem_adjoin_simple_self K a⟩
  have hpow : aL ^ p = algebraMap K L x := by
    apply Subtype.ext
    simp only [aL, SubmonoidClass.coe_pow, IntermediateField.algebraMap_apply]
    exact ha
  have hpL : (p : L) = 0 := by
    have hk : (p : k) = 0 := CharP.cast_eq_zero k p
    have hK : (p : K) = 0 := by rw [← map_natCast (algebraMap k K) p, hk, map_zero]
    rw [← map_natCast (algebraMap K L) p, hK, map_zero]
  have h0 : D (algebraMap K L x) = 0 := by
    rw [← hpow, Derivation.leibniz_pow, nsmul_eq_mul, hpL, zero_mul]
  rw [hD] at h0
  have h1 : LaurentSeries.hasseDeriv k 1 x = 0 :=
    (algebraMap K L).injective (by rw [h0, map_zero])
  have h2 : LaurentSeries.hasseDeriv k 1 x ≠ 0 := by
    show LaurentSeries.hasseDeriv k 1 (HahnSeries.single (1:ℤ) (1:k)) ≠ 0
    rw [LaurentSeries.hasseDeriv_single]
    simp [Ring.choose_one_right]
  exact h2 h1
