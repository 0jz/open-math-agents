import OMAStatements.S_mo_141774
import Mathlib

namespace OMA.W279

universe u

theorem key_pow {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (h2 : (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card ≤ 2) :
    ∀ j : ℕ, (Finset.univ.filter (fun x : G => x ^ (2 ^ j) = 1)).card ≤ 2 ^ j := by
  intro j
  induction j with
  | zero => simp [Finset.filter_eq']
  | succ j ih =>
    have h := Finset.card_le_mul_card_image (f := fun x : G => x ^ 2)
      (Finset.univ.filter (fun x : G => x ^ (2 ^ (j+1)) = 1)) 2 ?_
    · have himg : ((Finset.univ.filter (fun x : G => x ^ (2 ^ (j+1)) = 1)).image
          (fun x : G => x ^ 2)) ⊆ Finset.univ.filter (fun x : G => x ^ (2 ^ j) = 1) := by
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        obtain ⟨x, hx, rfl⟩ := hy
        rw [← pow_mul, ← pow_succ']; exact hx
      calc _ ≤ 2 * _ := h
        _ ≤ 2 * 2^j := Nat.mul_le_mul_left _ ((Finset.card_le_card himg).trans ih)
        _ = 2^(j+1) := by ring
    · intro b hb
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hb
      refine le_trans (Finset.card_le_card_of_injOn (fun x => x * x0⁻¹) ?_ ?_) h2
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [mul_pow, hx.2, inv_pow, mul_inv_cancel]
      · intro a _ b _ hab; exact mul_right_cancel hab

theorem Fbad (n : ℕ) : ∑ j ∈ Finset.range (n + 1), j * 2 ^ (j - 1) ≠ 2009 := by
  intro h
  rcases Nat.lt_or_ge n 9 with h9 | h9
  · have : ∑ j ∈ Finset.range (n + 1), j * 2 ^ (j - 1) ≤ ∑ j ∈ Finset.range 9, j * 2 ^ (j - 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have e : ∑ j ∈ Finset.range 9, j * 2 ^ (j - 1) = 1793 := by decide
    omega
  · have : ∑ j ∈ Finset.range 10, j * 2 ^ (j - 1) ≤ ∑ j ∈ Finset.range (n + 1), j * 2 ^ (j - 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have e : ∑ j ∈ Finset.range 10, j * 2 ^ (j - 1) = 4097 := by decide
    omega

theorem aux : ∀ (G : Type u) [CommGroup G] [Fintype G], ∏ x : G, orderOf x ≠ 2 ^ 2009 := by
  intro G _ _ hP
  classical
  have hord : ∀ x : G, ∃ k, orderOf x = 2 ^ k := by
    intro x
    have : orderOf x ∣ 2 ^ 2009 := hP ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
    exact ⟨k, hk⟩
  choose v hv using hord
  have hsum : ∑ x : G, v x = 2009 := by
    have : ∏ x : G, orderOf x = 2 ^ ∑ x : G, v x := by
      rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl (fun x _ => hv x)
    exact Nat.pow_right_injective le_rfl (this.symm.trans hP)
  have hpow : ∀ (x : G) (j : ℕ), x ^ (2 ^ j) = 1 ↔ v x ≤ j := by
    intro x j
    rw [← orderOf_dvd_iff_pow_eq_one, hv x, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  have hv' : ∀ x : G, v x = ((Finset.range 2010).filter (fun j => ¬ x ^ (2 ^ j) = 1)).card := by
    intro x
    have hle : v x ≤ 2009 :=
      hsum ▸ Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    have : (Finset.range 2010).filter (fun j => ¬ x ^ (2 ^ j) = 1) = Finset.range (v x) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, hpow]; omega
    rw [this, Finset.card_range]
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ, ∀ j, d j = (Finset.univ.filter (fun x : G => ¬ x ^ (2 ^ j) = 1)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ j, c j = (Finset.univ.filter (fun x : G => x ^ (2 ^ j) = 1)).card :=
    ⟨_, fun _ => rfl⟩
  have hlayer : ∑ j ∈ Finset.range 2010, d j = 2009 := by
    rw [← hsum]
    simp only [hd, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hv' x, Finset.card_filter]
  have hcd : ∀ j, c j + d j = Fintype.card G := fun j => by
    rw [hc, hd, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hK : ∀ j, Nat.card ((powMonoidHom (2 ^ j) : G →* G).ker) = c j := by
    intro j
    rw [hc]
    exact Nat.subtype_card _ (by simp [MonoidHom.mem_ker])
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 G := fun g => ⟨v g, by rw [← hv g]; exact pow_orderOf_eq_one g⟩
  obtain ⟨a, ha⟩ := (hG.to_subgroup ((powMonoidHom (2 ^ 1) : G →* G).ker)).exists_card_eq
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hn
  rw [hK] at ha
  have hc0 : c 0 = 1 := by rw [hc]; simp only [pow_zero, pow_one]; exact Finset.card_eq_one.2 ⟨1, by ext x; simp⟩
  have ha1 : a ≤ 1 := by
    by_contra hcon
    have h4 : 4 ∣ c 1 := by
      rw [ha]; exact pow_dvd_pow 2 (by omega : 2 ≤ a)
    have h4c : ∀ j, 4 ∣ c (j + 1) := by
      intro j
      refine h4.trans ?_
      rw [← hK, ← hK]
      apply Subgroup.card_dvd_of_le
      intro x hx
      rw [MonoidHom.mem_ker, powMonoidHom_apply] at hx ⊢
      rw [pow_one] at hx
      rw [pow_succ', pow_mul, hx, one_pow]
    have h4N : 4 ∣ Fintype.card G := by
      have := Subgroup.card_subgroup_dvd_card ((powMonoidHom (2 ^ 1) : G →* G).ker)
      rw [hK, Nat.card_eq_fintype_card] at this
      exact h4.trans this
    have h4d : ∀ j, 4 ∣ d (j + 1) := by
      intro j
      have := hcd (j + 1)
      exact (Nat.dvd_add_right (h4c j)).1 (this ▸ h4N)
    rw [Finset.sum_range_succ'] at hlayer
    have h4s : 4 ∣ ∑ j ∈ Finset.range 2009, d (j + 1) := Finset.dvd_sum (fun j _ => h4d j)
    have := hcd 0
    omega
  have h2 : (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card ≤ 2 := by
    have h := hc 1
    rw [pow_one] at h
    rw [← h, ha]
    calc 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) ha1
      _ = 2 := by norm_num
  have hcyc : IsCyclic G := by
    apply isCyclic_of_card_pow_eq_one_le
    intro m hm
    have h2e : 2 ^ (m.factorization 2) ∣ m := Nat.ordProj_dvd m 2
    refine le_trans (Finset.card_le_card ?_)
      ((key_pow h2 (m.factorization 2)).trans (Nat.le_of_dvd hm h2e))
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hpow]
    have : 2 ^ v x ∣ m := by rw [← hv x]; exact orderOf_dvd_of_pow_eq_one hx
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').1 this
  have hprod : ∏ x : G, orderOf x = ∏ m ∈ (Fintype.card G).divisors, m ^ Nat.totient m := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := orderOf) (t := (Fintype.card G).divisors)
      (fun x _ => by simp [orderOf_dvd_card])]
    refine Finset.prod_congr rfl (fun m hm => ?_)
    rw [Finset.prod_congr rfl (fun x hx => (Finset.mem_filter.1 hx).2), Finset.prod_const,
      IsCyclic.card_orderOf_eq_totient (Nat.dvd_of_mem_divisors hm)]
  rw [hn, Nat.divisors_prime_pow Nat.prime_two, Finset.prod_map] at hprod
  have hprod2 : ∏ x : G, orderOf x = 2 ^ ∑ j ∈ Finset.range (n + 1), j * 2 ^ (j - 1) := by
    rw [hprod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [Function.Embedding.coeFn_mk]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [Nat.totient_prime_pow Nat.prime_two hj, ← pow_mul]; simp
  exact Fbad n (Nat.pow_right_injective le_rfl (hprod2.symm.trans hP))

end OMA.W279

theorem OMA.solution : type_of% @OMA.S_mo_141774.main := OMA.W279.aux
