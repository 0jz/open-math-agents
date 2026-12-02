import OMAStatements.S_mo_127212

open MvPolynomial OMA.S_mo_127212

private lemma toGeneric_injective : Function.Injective toGeneric := by
  intro a b h
  ext m
  have hm := congrArg (MvPolynomial.coeff m) h
  simpa [toGeneric, MvPolynomial.coeff_map] using hm

private lemma toFiber_surjective (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective _ ZMod.intCast_surjective

private lemma exists_denom_mul (r : MvPolynomial (Fin 2) ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : ZXY, C (d : ℚ) * r = toGeneric s := by
  let d : ℕ := ∏ m ∈ r.support, (r.coeff m).den
  have hd_pos : 0 < d := Finset.prod_pos fun m _ => (r.coeff m).pos
  refine ⟨d, hd_pos, ∑ m ∈ r.support, monomial m (((d / (r.coeff m).den : ℕ) : ℤ) * (r.coeff m).num), ?_⟩
  ext m
  simp only [toGeneric, MvPolynomial.coeff_C_mul, map_sum, MvPolynomial.map_monomial,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ r.support
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hdvd : (r.coeff m).den ∣ d := Finset.dvd_prod_of_mem _ hm
      have hden_ne : ((r.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r.coeff m).den_nz
      have hdiv : ((d / (r.coeff m).den : ℕ) : ℚ) = (d : ℚ) / (r.coeff m).den := by
        rw [Nat.cast_div hdvd hden_ne]
      rw [hdiv]
      nth_rw 1 [← Rat.num_div_den (r.coeff m)]
      ring
    · intro k _ hkm
      simp [hkm]
    · intro h
      exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : k ≠ m := fun h => hm (h ▸ hk)
    simp [hkm]

private lemma generic_clear_denom (P : Ideal ZXY) (x : MvPolynomial (Fin 2) ℚ)
    (hx : x ∈ P.map toGeneric) :
    ∃ d : ℕ, 0 < d ∧ ∃ g ∈ P, C (d : ℚ) * x = toGeneric g := by
  change x ∈ Submodule.span (MvPolynomial (Fin 2) ℚ) (toGeneric '' (P : Set ZXY)) at hx
  refine Submodule.span_induction
    (p := fun x _ => ∃ d : ℕ, 0 < d ∧ ∃ g ∈ P, C (d : ℚ) * x = toGeneric g)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨1, one_pos, g, hg, by simp⟩
  · exact ⟨1, one_pos, 0, P.zero_mem, by simp⟩
  · rintro x y _ _ ⟨dx, hdx, gx, hgx, hxeq⟩ ⟨dy, hdy, gy, hgy, hyeq⟩
    refine ⟨dx * dy, mul_pos hdx hdy, (dy : ZXY) * gx + (dx : ZXY) * gy,
      P.add_mem (P.mul_mem_left _ hgx) (P.mul_mem_left _ hgy), ?_⟩
    calc C ((dx * dy : ℕ) : ℚ) * (x + y)
        = C (dy : ℚ) * (C (dx : ℚ) * x) + C (dx : ℚ) * (C (dy : ℚ) * y) := by
          simp only [Nat.cast_mul, map_mul]; ring
      _ = C (dy : ℚ) * toGeneric gx + C (dx : ℚ) * toGeneric gy := by rw [hxeq, hyeq]
      _ = toGeneric ((dy : ZXY) * gx + (dx : ZXY) * gy) := by
          simp only [map_add, map_mul, show toGeneric (dy : ZXY) = C (dy : ℚ) by simp [toGeneric],
            show toGeneric (dx : ZXY) = C (dx : ℚ) by simp [toGeneric]]
  · rintro r x _ ⟨d, hd, g, hg, heq⟩
    obtain ⟨dr, hdr, sr, hreq⟩ := exists_denom_mul r
    refine ⟨dr * d, mul_pos hdr hd, sr * g, P.mul_mem_left _ hg, ?_⟩
    calc C ((dr * d : ℕ) : ℚ) * (r • x)
        = (C (dr : ℚ) * r) * (C (d : ℚ) * x) := by
          simp only [Nat.cast_mul, map_mul, smul_eq_mul]; ring
      _ = toGeneric sr * toGeneric g := by rw [hreq, heq]
      _ = toGeneric (sr * g) := (map_mul _ _ _).symm

private lemma prime_iff (P : Ideal ZXY) :
    P.IsPrime ↔
      (∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧ J.comap toGeneric = P) ∨
      (∃ p : ℕ, p.Prime ∧ ∃ J : Ideal (MvPolynomial (Fin 2) (ZMod p)),
        J.IsPrime ∧ J.comap (toFiber p) = P) := by
  constructor
  · intro hP
    by_cases h_int : ∀ m : ℤ, m ≠ 0 → (m : ZXY) ∉ P
    · left
      let J : Ideal (MvPolynomial (Fin 2) ℚ) := P.map toGeneric
      have h_comap : J.comap toGeneric = P := by
        refine le_antisymm ?_ Ideal.le_comap_map
        intro f hf
        obtain ⟨d, hd, g, hg, heq⟩ := generic_clear_denom P (toGeneric f) hf
        have h_eq : toGeneric ((d : ZXY) * f) = toGeneric g := by
          rw [map_mul, show toGeneric (d : ZXY) = C (d : ℚ) by simp [toGeneric], heq]
        have h_mul : (d : ZXY) * f = g := toGeneric_injective h_eq
        have hd_mem : (d : ZXY) * f ∈ P := h_mul ▸ hg
        rcases hP.mem_or_mem hd_mem with hdP | hfP
        · exact absurd hdP (h_int (d : ℤ) (Int.natCast_ne_zero.mpr hd.ne'))
        · exact hfP
      refine ⟨J, ⟨?_, ?_⟩, h_comap⟩
      · intro htop
        have h1 : (1 : ZXY) ∈ J.comap toGeneric := by simp [htop]
        rw [h_comap] at h1
        exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
      · intro a b hab
        obtain ⟨da, hda, sa, ha⟩ := exists_denom_mul a
        obtain ⟨db, hdb, sb, hb⟩ := exists_denom_mul b
        have h_prod : toGeneric (sa * sb) ∈ J := by
          rw [map_mul, ← ha, ← hb]
          have hmul : (C (da : ℚ) * a) * (C (db : ℚ) * b) =
              (C (da : ℚ) * C (db : ℚ)) * (a * b) := by ring
          rw [hmul]
          exact J.mul_mem_left _ hab
        have h_memP : sa * sb ∈ P := by
          rw [← h_comap]
          exact h_prod
        rcases hP.mem_or_mem h_memP with hsa | hsb
        · left
          have hda_mem : C (da : ℚ) * a ∈ J := ha ▸ Ideal.mem_map_of_mem toGeneric hsa
          have hda_ne : (da : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hda.ne'
          have h_inv : a = C ((da : ℚ)⁻¹) * (C (da : ℚ) * a) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hda_ne, map_one, one_mul]
          rw [h_inv]
          exact J.mul_mem_left _ hda_mem
        · right
          have hdb_mem : C (db : ℚ) * b ∈ J := hb ▸ Ideal.mem_map_of_mem toGeneric hsb
          have hdb_ne : (db : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdb.ne'
          have h_inv : b = C ((db : ℚ)⁻¹) * (C (db : ℚ) * b) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdb_ne, map_one, one_mul]
          rw [h_inv]
          exact J.mul_mem_left _ hdb_mem
    · right
      push Not at h_int
      obtain ⟨m, hm_ne, hm_mem⟩ := h_int
      have h_nat : ∃ k : ℕ, 2 ≤ k ∧ (k : ZXY) ∈ P := by
        refine ⟨m.natAbs, ?_, ?_⟩
        · have hk0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm_ne
          have hk1 : m.natAbs ≠ 1 := by
            intro h1
            rcases Int.natAbs_eq_iff.mp h1 with hpos | hneg
            · norm_num [hpos] at hm_mem
              exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr hm_mem)
            · norm_num [hneg] at hm_mem
              exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (by simpa using P.neg_mem hm_mem))
          omega
        · rcases Int.natAbs_eq m with hpos | hneg
          · rw [hpos, Int.cast_natCast] at hm_mem
            exact hm_mem
          · rw [hneg, Int.cast_neg, Int.cast_natCast] at hm_mem
            exact P.neg_mem_iff.mp hm_mem
      classical
      let p : ℕ := Nat.find h_nat
      have hp_spec := Nat.find_spec h_nat
      have hp_ge2 : 2 ≤ p := hp_spec.1
      have hp_mem : (p : ZXY) ∈ P := hp_spec.2
      have hp_prime : p.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨hp_ge2, fun d hd_ge2 hd_lt hd_dvd => ?_⟩
        obtain ⟨q, hq⟩ := hd_dvd
        have hq_ge2 : 2 ≤ q := by nlinarith
        have hq_lt : q < p := by nlinarith
        have hp_prod : (d : ZXY) * (q : ZXY) ∈ P := by
          rw [← Nat.cast_mul, ← hq]
          exact hp_mem
        rcases hP.mem_or_mem hp_prod with hdP | hqP
        · exact Nat.find_min h_nat hd_lt ⟨hd_ge2, hdP⟩
        · exact Nat.find_min h_nat hq_lt ⟨hq_ge2, hqP⟩
      have hker : RingHom.ker (toFiber p) ≤ P := by
        intro f hf
        rw [RingHom.mem_ker] at hf
        rw [f.as_sum]
        refine P.sum_mem fun m _ => ?_
        have hcoeff : ((MvPolynomial.coeff m f : ℤ) : ZMod p) = 0 := by
          have := congrArg (MvPolynomial.coeff m) hf
          simpa [toFiber, MvPolynomial.coeff_map] using this
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcoeff
        obtain ⟨c, hc⟩ := hcoeff
        have hmon : monomial m (MvPolynomial.coeff m f) = (p : ZXY) * monomial m c := by
          rw [hc, show (p : ZXY) = C (p : ℤ) by simp, C_mul_monomial]
        rw [hmon]
        exact P.mul_mem_right _ hp_mem
      let J : Ideal (MvPolynomial (Fin 2) (ZMod p)) := P.map (toFiber p)
      have h_comap : J.comap (toFiber p) = P := by
        rw [Ideal.comap_map_of_surjective _ (toFiber_surjective p)]
        exact sup_eq_left.mpr hker
      refine ⟨p, hp_prime, J, ⟨?_, ?_⟩, h_comap⟩
      · intro htop
        have h1 : (1 : ZXY) ∈ J.comap (toFiber p) := by simp [htop]
        rw [h_comap] at h1
        exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
      · intro a b hab
        obtain ⟨a', rfl⟩ := toFiber_surjective p a
        obtain ⟨b', rfl⟩ := toFiber_surjective p b
        have h_prod : a' * b' ∈ P := by
          rw [← h_comap]
          simpa [map_mul] using hab
        rcases hP.mem_or_mem h_prod with ha' | hb'
        · exact Or.inl (Ideal.mem_map_of_mem _ ha')
        · exact Or.inr (Ideal.mem_map_of_mem _ hb')
  · rintro (⟨J, hJ, rfl⟩ | ⟨p, _, J, hJ, rfl⟩)
    · exact hJ.comap toGeneric
    · exact hJ.comap (toFiber p)

private lemma fiber_comap_isMaximal (p : ℕ) (J : Ideal (MvPolynomial (Fin 2) (ZMod p)))
    (hJ : J.IsMaximal) : (J.comap (toFiber p)).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
  · intro h1
    rw [Ideal.mem_comap, map_one] at h1
    exact hJ.ne_top ((Ideal.eq_top_iff_one J).mpr h1)
  · intro Q x hJQ hx_nmem hx_mem
    have hfx_nmem : toFiber p x ∉ J := fun h => hx_nmem (Ideal.mem_comap.mpr h)
    have h1_sup : (1 : MvPolynomial (Fin 2) (ZMod p)) ∈ J ⊔ Ideal.span {toFiber p x} :=
      (Ideal.isMaximal_iff.mp hJ).2 (J ⊔ Ideal.span {toFiber p x}) (toFiber p x)
        le_sup_left hfx_nmem (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rcases Submodule.mem_sup.mp h1_sup with ⟨j, hj, y, hy, hjy⟩
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨r, rfl⟩ := hy
    obtain ⟨a, rfl⟩ := toFiber_surjective p j
    obtain ⟨b, rfl⟩ := toFiber_surjective p r
    have haQ : a ∈ Q := hJQ (Ideal.mem_comap.mpr hj)
    have hker : 1 - (a + x * b) ∈ J.comap (toFiber p) := by
      rw [Ideal.mem_comap, map_sub, map_one, map_add, map_mul, hjy, sub_self]
      exact J.zero_mem
    have hkerQ : 1 - (a + x * b) ∈ Q := hJQ hker
    have hsumQ : a + x * b ∈ Q := Q.add_mem haQ (Q.mul_mem_right b hx_mem)
    have h1Q : (1 - (a + x * b)) + (a + x * b) ∈ Q := Q.add_mem hkerQ hsumQ
    simpa using h1Q

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  refine ⟨prime_iff, ?_⟩
  intro I _ P
  constructor
  · rintro ⟨hIP, hP_max⟩
    have hP_prime : P.IsPrime := hP_max.isPrime
    rcases (prime_iff P).mp hP_prime with ⟨J, hJ_prime, hJ_comap⟩ | ⟨p, hp, J, _, hJ_comap⟩
    · exfalso
      let K := ZXY ⧸ P
      let _ : Field K := Ideal.Quotient.field P
      have h_int_not : ∀ m : ℤ, m ≠ 0 → (m : ZXY) ∉ P := by
        intro m hm hmem
        rw [← hJ_comap, Ideal.mem_comap] at hmem
        have hrat : (m : MvPolynomial (Fin 2) ℚ) ∈ J := by
          simpa [toGeneric] using hmem
        have hne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
        have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ J := by
          rw [show (1 : MvPolynomial (Fin 2) ℚ) = C ((m : ℚ)⁻¹) * (m : MvPolynomial (Fin 2) ℚ) by
            rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ), ← map_mul,
              inv_mul_cancel₀ hne, map_one]]
          exact J.mul_mem_left _ hrat
        exact hJ_prime.ne_top ((Ideal.eq_top_iff_one J).mpr h1)
      have _ : CharZero K := ⟨by
        intro a b hab
        have h_sub : (((a : ℤ) - (b : ℤ) : ℤ) : ZXY) ∈ P := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          push_cast
          exact sub_eq_zero.mpr hab
        by_contra hne
        have hd_ne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
        exact h_int_not _ hd_ne h_sub⟩
      let φ : (ZXY ⧸ I) →ₗ[ℤ] K :=
        { toFun := Ideal.Quotient.factor hIP
          map_add' := map_add _
          map_smul' := fun c x => by simp [zsmul_eq_mul] }
      have hφ_surj : Function.Surjective φ := Ideal.Quotient.factor_surjective hIP
      have _ : Module.Finite ℤ K := Module.Finite.of_surjective φ hφ_surj
      have h_int_half : IsIntegral ℤ ((2 : K)⁻¹) :=
        Algebra.IsIntegral.isIntegral (R := ℤ) ((2 : K)⁻¹)
      obtain ⟨q, hq_monic, hq_root⟩ := h_int_half
      rw [Polynomial.eval₂_eq_sum_range] at hq_root
      have h2_ne : (2 : K) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℤ) ≠ 0)
      have h_mul : (2 : K) ^ q.natDegree *
          ∑ i ∈ Finset.range (q.natDegree + 1), algebraMap ℤ K (q.coeff i) * (2 : K)⁻¹ ^ i = 0 := by
        rw [hq_root, mul_zero]
      rw [Finset.mul_sum] at h_mul
      have h_cast : (∑ i ∈ Finset.range (q.natDegree + 1),
          q.coeff i * (2 : ℤ) ^ (q.natDegree - i) : ℤ) = (0 : ℤ) := by
        rw [← Int.cast_inj (α := K), Int.cast_zero, Int.cast_sum]
        rw [← h_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        push_cast
        have hpow : (2 : K) ^ q.natDegree = (2 : K) ^ (q.natDegree - i) * (2 : K) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        rw [hpow]
        have hinv : (2 : K) ^ i * (2 : K)⁻¹ ^ i = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h2_ne, one_pow]
        symm
        calc (2 : K) ^ (q.natDegree - i) * (2 : K) ^ i * (algebraMap ℤ K (q.coeff i) * (2 : K)⁻¹ ^ i)
            = (q.coeff i : K) * (2 : K) ^ (q.natDegree - i) * ((2 : K) ^ i * (2 : K)⁻¹ ^ i) := by
              simp only [eq_intCast]; ring
          _ = (q.coeff i : K) * (2 : K) ^ (q.natDegree - i) := by rw [hinv, mul_one]
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        show q.coeff q.natDegree = q.leadingCoeff from rfl, hq_monic.leadingCoeff] at h_cast
      have hdvd : (2 : ℤ) ∣ ∑ i ∈ Finset.range q.natDegree, q.coeff i * (2 : ℤ) ^ (q.natDegree - i) := by
        refine Finset.dvd_sum fun i hi => ?_
        have hi_lt : i < q.natDegree := Finset.mem_range.mp hi
        exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
      obtain ⟨t, ht⟩ := hdvd
      omega
    · refine ⟨p, hp, J, ?_, ?_, hJ_comap⟩
      · refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
        · intro h1
          have h1P : (1 : ZXY) ∈ P := by rw [← hJ_comap]; simpa using h1
          exact hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)
        · intro Q y hJQ hy_nmem hy_mem
          obtain ⟨x, rfl⟩ := toFiber_surjective p y
          have hx_nmem : x ∉ P := fun hx => hy_nmem (by rwa [← hJ_comap] at hx)
          have h1_sup : (1 : ZXY) ∈ P ⊔ Ideal.span {x} :=
            (Ideal.isMaximal_iff.mp hP_max).2 (P ⊔ Ideal.span {x}) x
              le_sup_left hx_nmem (Ideal.mem_sup_right (Ideal.subset_span rfl))
          rcases Submodule.mem_sup.mp h1_sup with ⟨a, ha, z, hz, haz⟩
          rw [Ideal.mem_span_singleton] at hz
          obtain ⟨b, rfl⟩ := hz
          have haJ : toFiber p a ∈ J := by
            rw [← hJ_comap] at ha
            exact ha
          have haQ : toFiber p a ∈ Q := hJQ haJ
          have hbQ : toFiber p x * toFiber p b ∈ Q := Q.mul_mem_right _ hy_mem
          have h1Q : toFiber p a + toFiber p x * toFiber p b ∈ Q := Q.add_mem haQ hbQ
          rwa [← map_mul, ← map_add, haz, map_one] at h1Q
      · rw [Ideal.map_le_iff_le_comap, hJ_comap]
        exact hIP
  · rintro ⟨p, _, J, hJ_max, hIJ, hJ_comap⟩
    refine ⟨?_, ?_⟩
    · calc I ≤ (I.map (toFiber p)).comap (toFiber p) := Ideal.le_comap_map
        _ ≤ J.comap (toFiber p) := Ideal.comap_mono hIJ
        _ = P := hJ_comap
    · rw [← hJ_comap]
      exact fiber_comap_isMaximal p J hJ_max
