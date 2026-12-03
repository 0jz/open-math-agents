import OMAStatements.S_arxiv_2004_12048

open OMA.S_arxiv_2004_12048

private lemma int_not_dvd_two_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p : ℤ) ∣ 2 := by
  intro h
  have hnat : p ∣ 2 := by exact_mod_cast h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hnat
  have hge : 2 ≤ p := hp.two_le
  omega

private lemma hensel_lift_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hleg : legendreSym p a = 1) :
    ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ((p : ℤ) ^ k) ∣ x ^ 2 - a := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have ha0 : (a : ZMod p) ≠ 0 := by
        intro h0
        exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h0)
      have hsq : IsSquare (a : ZMod p) := (legendreSym.eq_one_iff p ha0).1 hleg
      rcases hsq with ⟨r, hr⟩
      refine ⟨(r.val : ℤ), ?_⟩
      rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sq, ← hr]
      ring
    | succ m =>
      obtain ⟨x, hx⟩ := ih (by omega)
      rcases hx with ⟨t, ht⟩
      have hp : p.Prime := Fact.out
      have hpx : ¬ (p : ℤ) ∣ x := by
        intro hd
        have hpk : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (by omega)
        have hd2 : (p : ℤ) ∣ x ^ 2 - a := hpk.trans ⟨t, ht⟩
        have hdx2 : (p : ℤ) ∣ x ^ 2 := dvd_pow hd (by norm_num)
        have hda : (p : ℤ) ∣ a := by
          have := dvd_sub hdx2 hd2
          simpa using this
        exact ha hda
      have hp2x : ¬ (p : ℤ) ∣ 2 * x := by
        intro hd
        have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
        rcases hpint.dvd_or_dvd hd with h1 | h2
        · exact int_not_dvd_two_of_odd_prime hp hp2 h1
        · exact hpx h2
      have h2x_ne : ((2 * x : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        exact hp2x ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x) p).1 h0)
      let u0 : ZMod p := (-(t : ZMod p)) * (((2 * x : ℤ) : ZMod p))⁻¹
      let u : ℤ := (u0.val : ℤ)
      have hu_dvd : (p : ℤ) ∣ 2 * x * u + t := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hval : (u : ZMod p) = u0 := by
          simp [u, ZMod.natCast_zmod_val]
        rw [hval]
        dsimp only [u0]
        have hmul : (2 * (x : ZMod p)) * (-(t : ZMod p) * ((2 * x : ℤ) : ZMod p)⁻¹) = -(t : ZMod p) := by
          have hcast : (2 * (x : ZMod p)) = ((2 * x : ℤ) : ZMod p) := by push_cast; ring
          rw [hcast, mul_comm (-(t : ZMod p)), ← mul_assoc, mul_inv_cancel₀ h2x_ne, one_mul]
        rw [hmul, neg_add_cancel]
      rcases hu_dvd with ⟨s, hs⟩
      refine ⟨x + u * (p : ℤ) ^ (m + 1), ?_⟩
      have hexp : (x + u * (p : ℤ) ^ (m + 1)) ^ 2 - a =
          (p : ℤ) ^ (m + 2) * (s + u ^ 2 * (p : ℤ) ^ m) := by
        have hpow1 : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ (m + 1) * (p : ℤ) := pow_succ _ (m + 1)
        have hpow2 : (p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m + 1) = (p : ℤ) ^ (m + 2) * (p : ℤ) ^ m := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc
          (x + u * (p : ℤ) ^ (m + 1)) ^ 2 - a
              = (x ^ 2 - a) + (2 * x * u) * (p : ℤ) ^ (m + 1) +
                  u ^ 2 * ((p : ℤ) ^ (m + 1) * (p : ℤ) ^ (m + 1)) := by ring
          _ = (p : ℤ) ^ (m + 1) * (2 * x * u + t) +
                  u ^ 2 * ((p : ℤ) ^ (m + 2) * (p : ℤ) ^ m) := by rw [ht, hpow2]; ring
          _ = (p : ℤ) ^ (m + 1) * ((p : ℤ) * s) +
                  u ^ 2 * ((p : ℤ) ^ (m + 2) * (p : ℤ) ^ m) := by rw [hs]
          _ = (p : ℤ) ^ (m + 2) * (s + u ^ 2 * (p : ℤ) ^ m) := by rw [hpow1]; ring
      exact ⟨s + u ^ 2 * (p : ℤ) ^ m, hexp⟩

private lemma part1 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k)
    (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (legendreSym p a = -1 → ∀ x : ZMod (p ^ k), x ^ 2 ≠ (a : ZMod (p ^ k))) ∧
    (legendreSym p a = 1 → ∃ x : ZMod (p ^ k), x ≠ -x ∧
      {y : ZMod (p ^ k) | y ^ 2 = (a : ZMod (p ^ k))} = {x, -x}) := by
  have hp : p.Prime := Fact.out
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  refine ⟨?_, ?_⟩
  · intro hleg x hx
    have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hproj := congrArg (ZMod.castHom hdvd (ZMod p)) hx
    simp only [map_pow, map_intCast] at hproj
    have hsq : IsSquare (a : ZMod p) := ⟨ZMod.castHom hdvd (ZMod p) x, by rw [← sq, hproj]⟩
    exact (legendreSym.eq_neg_one_iff p).1 hleg hsq
  · intro hleg
    obtain ⟨x0, hx0⟩ := hensel_lift_sq p hp2 a ha hleg k hk
    have hpx0 : ¬ (p : ℤ) ∣ x0 := by
      intro hd
      have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ (by omega)
      have hda : (p : ℤ) ∣ a := by
        have hsub := dvd_sub (dvd_pow hd (by norm_num : 2 ≠ 0)) (hpk.trans hx0)
        have hring : x0 ^ 2 - (x0 ^ 2 - a) = a := by ring
        rwa [hring] at hsub
      exact ha hda
    have hp2x0 : ¬ (p : ℤ) ∣ 2 * x0 := by
      intro hd
      rcases hpint.dvd_or_dvd hd with h1 | h2
      · exact int_not_dvd_two_of_odd_prime hp hp2 h1
      · exact hpx0 h2
    set x : ZMod (p ^ k) := (x0 : ZMod (p ^ k))
    have hxsq : x ^ 2 = (a : ZMod (p ^ k)) := by
      have h0 : ((x0 ^ 2 - a : ℤ) : ZMod (p ^ k)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hx0
      push_cast at h0
      exact sub_eq_zero.1 h0
    refine ⟨x, ?_, ?_⟩
    · intro hneg
      have h20 : ((2 * x0 : ℤ) : ZMod (p ^ k)) = 0 := by
        push_cast
        calc (2 : ZMod (p ^ k)) * x = x + x := by ring
          _ = x + (-x) := by conv_rhs => rw [← hneg]
          _ = 0 := add_neg_cancel x
      have hd : ((p ^ k : ℕ) : ℤ) ∣ 2 * x0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h20
      have hd1 : (p : ℤ) ∣ 2 * x0 := (dvd_pow_self (p : ℤ) (by omega : k ≠ 0)).trans (by exact_mod_cast hd)
      exact hp2x0 hd1
    · ext y
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        let y0 : ℤ := (y.val : ℤ)
        have hy_cast : (y0 : ZMod (p ^ k)) = y := by
          simp [y0, ZMod.natCast_zmod_val]
        have hdiff0 : ((y0 ^ 2 - x0 ^ 2 : ℤ) : ZMod (p ^ k)) = 0 := by
          push_cast
          rw [hy_cast, hy, hxsq, sub_self]
        have hdvd : (p : ℤ) ^ k ∣ (y0 - x0) * (y0 + x0) := by
          have h1 : ((p ^ k : ℕ) : ℤ) ∣ y0 ^ 2 - x0 ^ 2 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hdiff0
          have h2 : y0 ^ 2 - x0 ^ 2 = (y0 - x0) * (y0 + x0) := by ring
          rw [h2] at h1
          exact_mod_cast h1
        by_cases hplus : (p : ℤ) ∣ y0 + x0
        · have hnotminus : ¬ (p : ℤ) ∣ y0 - x0 := by
            intro hminus
            have h2x : (p : ℤ) ∣ 2 * x0 := by
              have := dvd_sub hplus hminus
              have hring : y0 + x0 - (y0 - x0) = 2 * x0 := by ring
              rwa [hring] at this
            exact hp2x0 h2x
          have hcop : IsCoprime ((p : ℤ) ^ k) (y0 - x0) :=
            (hpint.coprime_iff_not_dvd.2 hnotminus).pow_left
          have hdvd_plus : (p : ℤ) ^ k ∣ y0 + x0 := hcop.dvd_of_dvd_mul_left hdvd
          right
          have h0 : ((y0 + x0 : ℤ) : ZMod (p ^ k)) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact_mod_cast hdvd_plus
          push_cast at h0
          rw [hy_cast] at h0
          exact eq_neg_of_add_eq_zero_left h0
        · have hcop : IsCoprime ((p : ℤ) ^ k) (y0 + x0) :=
            (hpint.coprime_iff_not_dvd.2 hplus).pow_left
          have hdvd_minus : (p : ℤ) ^ k ∣ y0 - x0 := hcop.dvd_of_dvd_mul_right hdvd
          left
          have h0 : ((y0 - x0 : ℤ) : ZMod (p ^ k)) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact_mod_cast hdvd_minus
          push_cast at h0
          rw [hy_cast] at h0
          exact sub_eq_zero.1 h0
      · rintro (rfl | rfl)
        · exact hxsq
        · rw [neg_sq]; exact hxsq

private lemma addEquiv_zmod_apply {N : ℕ} [NeZero N] (f : ZMod N ≃+ ZMod N) (a : ZMod N) :
    f a = a * f 1 := by
  have h1 : a = a.val • (1 : ZMod N) := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [h1]
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12048.main := by
  refine ⟨fun p _ hp2 k hk a ha => part1 p hp2 k hk a ha, ?_⟩
  intro p r m _ hp2 hr hm1 hmp _
  have hp : p.Prime := Fact.out
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hpr_gt2 : 2 < p ^ r := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 2 < 3 := by norm_num
      _ ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  haveI : NeZero (p ^ r) := ⟨by omega⟩
  have h1_ne_neg1 : (1 : ZMod (p ^ r)) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod (p ^ r)) = 0 := by
      have : (1 : ZMod (p ^ r)) + 1 = 0 := by
        conv_rhs => rw [← add_neg_cancel (1 : ZMod (p ^ r))]
        rw [← h]
      simpa [one_add_one_eq_two] using this
    have hd : p ^ r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ r)).1 h2
    have hle : p ^ r ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  refine ⟨?_, ?_⟩
  · ext f
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hf
      have hq1 := hf 1
      simp only [q] at hq1
      rw [QuotientAddGroup.eq] at hq1
      rw [AddSubgroup.mem_zmultiples_iff] at hq1
      rcases hq1 with ⟨z, hz⟩
      have hval1 : (1 : ZMod (p ^ r)).val = 1 := ZMod.val_one'' (by omega)
      rw [hval1] at hz
      have hpr_pos : ((p : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by exact_mod_cast hp.ne_zero)
      have hz_eq : ((m : ℚ) * ((f 1).val : ℚ) ^ 2 - (m : ℚ)) / (p : ℚ) ^ r = -(z : ℚ) := by
        have hsmul : z • (1 : ℚ) = (z : ℚ) := by simp
        rw [hsmul] at hz
        have : -(((m * (f 1).val ^ 2 : ℕ) : ℚ) / (p : ℚ) ^ r) +
            ((m * 1 ^ 2 : ℕ) : ℚ) / (p : ℚ) ^ r = (z : ℚ) := hz.symm
        push_cast at this
        field_simp [hpr_pos] at this ⊢
        linarith
      have hz_int : (m : ℤ) * (((f 1).val : ℤ) ^ 2 - 1) = (-z) * (p : ℤ) ^ r := by
        have hq : (m : ℚ) * (((f 1).val : ℚ) ^ 2 - 1) = (-(z : ℚ)) * (p : ℚ) ^ r := by
          have := (div_eq_iff hpr_pos).1 hz_eq
          linarith
        exact_mod_cast hq
      have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := by
        intro hd
        have hnat : p ∣ m := by exact_mod_cast hd
        have hle : p ≤ m := Nat.le_of_dvd (by omega) hnat
        omega
      have hcop : IsCoprime ((p : ℤ) ^ r) (m : ℤ) :=
        (hpint.coprime_iff_not_dvd.2 hpm).pow_left
      have hdvd : (p : ℤ) ^ r ∣ ((f 1).val : ℤ) ^ 2 - 1 :=
        hcop.dvd_of_dvd_mul_left ⟨-z, by linarith⟩
      have hf1_sq : (f 1) ^ 2 = (1 : ZMod (p ^ r)) := by
        have h0 : ((((f 1).val : ℤ) ^ 2 - 1 : ℤ) : ZMod (p ^ r)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact_mod_cast hdvd
        push_cast at h0
        rw [ZMod.natCast_zmod_val] at h0
        exact sub_eq_zero.1 h0
      have hp_not_1 : ¬ (p : ℤ) ∣ 1 := by
        intro hd
        have hnat : p ∣ 1 := by exact_mod_cast hd
        have := Nat.le_of_dvd one_pos hnat
        have := hp.two_le
        omega
      obtain ⟨x, _, hset⟩ := (part1 p hp2 r hr 1 hp_not_1).2 (by simp)
      have h1_mem : (1 : ZMod (p ^ r)) ∈ ({x, -x} : Set (ZMod (p ^ r))) := by
        rw [← hset]; simp
      have hf1_mem : f 1 ∈ ({x, -x} : Set (ZMod (p ^ r))) := by
        rw [← hset]; simpa using hf1_sq
      have hf1_cases : f 1 = 1 ∨ f 1 = -1 := by
        rcases h1_mem with h1x | h1nx <;> rcases hf1_mem with hfx | hfnx
        · left; rw [hfx, ← h1x]
        · right; rw [hfnx, ← h1x]
        · right; rw [hfx, ← neg_neg x, ← h1nx]
        · left; rw [hfnx, ← h1nx]
      rcases hf1_cases with h1 | hm1'
      · left
        ext a
        rw [addEquiv_zmod_apply f a, h1, mul_one]
        rfl
      · right
        ext a
        rw [addEquiv_zmod_apply f a, hm1', mul_neg_one]
        rfl
    · rintro (rfl | rfl)
      · intro a; rfl
      · intro a
        simp only [AddEquiv.neg_apply, q]
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        have hsq_mod : (((((-a).val : ℤ) ^ 2 - (a.val : ℤ) ^ 2 : ℤ)) : ZMod (p ^ r)) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_sq, sub_self]
        have hdvd : ((p ^ r : ℕ) : ℤ) ∣ ((-a).val : ℤ) ^ 2 - (a.val : ℤ) ^ 2 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hsq_mod
        rcases hdvd with ⟨t, ht⟩
        refine ⟨-(m : ℤ) * t, ?_⟩
        have hpr_pos : ((p : ℚ) ^ r) ≠ 0 := pow_ne_zero r (by exact_mod_cast hp.ne_zero)
        have hq : (((-a).val : ℚ) ^ 2 - (a.val : ℚ) ^ 2) = (p : ℚ) ^ r * (t : ℚ) := by
          exact_mod_cast ht
        simp only [zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        push_cast
        field_simp [hpr_pos]
        linarith
  · intro heq
    have h1 := congrArg (fun (e : ZMod (p ^ r) ≃+ ZMod (p ^ r)) => e 1) heq
    exact h1_ne_neg1 h1
