import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

open ConjugacyClassSizes

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  intro h G _ _ _ hdistinct hrat hcenter heven
  have hnonab : ∃ g h : G, g * h ≠ h * g := by
    by_contra! hab
    have htop : Subgroup.center G = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [Subgroup.mem_center_iff]
      exact fun y => hab y x
    rw [htop] at hcenter
    exact top_ne_bot hcenter
  have hinv : ∀ x : G, IsConj x x⁻¹ := by
    intro x
    have hcard_gt : 1 < Nat.card G := Finite.one_lt_card
    have hcop : (Nat.card G).Coprime (Nat.card G - 1) := by
      refine Nat.coprime_of_dvd fun k hk hk1 hk2 => ?_
      have hd := Nat.dvd_sub hk1 hk2
      rw [Nat.sub_sub_self (by omega)] at hd
      exact hk.not_dvd_one hd
    have hpow : x ^ (Nat.card G - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (by omega), Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hc := hrat x (Nat.card G - 1) hcop
    rwa [hpow] at hc
  have hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    by_contra! hno
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpg : IsPGroup 2 G := by
      rw [IsPGroup.iff_card]
      have hcard_ne0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
      refine ⟨(Nat.card G).factorization 2, ?_⟩
      calc
        Nat.card G
            = ∏ p ∈ (Nat.card G).primeFactors, p ^ (Nat.card G).factorization p :=
            (Nat.prod_factorization_pow_eq_self hcard_ne0).symm
        _ = ∏ p ∈ ({2} : Finset ℕ), p ^ (Nat.card G).factorization p := by
            refine Finset.prod_subset (fun p hp => ?_) (fun p hp_mem hp_not => ?_)
            · rw [Nat.mem_primeFactors] at hp
              have hnot : ¬ Odd p := fun ho => hno p hp.1 ho hp.2.1
              rw [Nat.not_odd_iff_even] at hnot
              simp [(Nat.Prime.even_iff hp.1).mp hnot]
            · simp only [Finset.mem_singleton] at hp_mem
              subst hp_mem
              rw [Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
                hp_not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hcard_ne0⟩)), pow_zero]
        _ = 2 ^ (Nat.card G).factorization 2 := by simp
    have hnt := hpg.center_nontrivial
    rw [hcenter] at hnt
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hnt
    simp only [Subgroup.mem_bot] at hx hy
    exact hxy (Subtype.ext (hx.trans hy.symm))
  obtain ⟨p, hp, hp_odd, hp_dvd⟩ := hodd
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    exact absurd hp_odd (by decide)
  have h2_dvd : 2 ∣ Nat.card G := even_iff_two_dvd.mp heven
  have hcop2p : Nat.Coprime 2 p :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun hd => hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
  have h2p_dvd : 2 * p ∣ Nat.card G := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have h6 : 6 ≤ Nat.card G := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hle := Nat.le_of_dvd Nat.card_pos h2p_dvd
    omega
  exact h G hdistinct hrat hcenter heven h6 ⟨p, hp, hp_odd, hp_dvd⟩ hnonab hinv
