import OMAStatements.S_mo_387071

namespace OMA.Sol387071

theorem key (n : ℕ) (hn : 1 ≤ n) (hd : n ∣ 2 ^ n - 1) : n = 1 := by
  by_contra h1
  have hp := Nat.minFac_prime h1
  set p := n.minFac with hpdef
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp2n : p ∣ 2 ^ n - 1 := hpn.trans hd
  have hpos2 : ∀ k : ℕ, 1 ≤ 2 ^ k := fun k => Nat.one_le_two_pow
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp2n
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ n = 2 * t := ⟨2 ^ (n - 1), by rw [← pow_succ']; congr 1; omega⟩
    have h3 := hpos2 n
    rw [ht] at hp2n h3
    omega
  have hcop : ∀ k, Nat.Coprime p (2 ^ k) := fun k =>
    Nat.Coprime.pow_right k ((Nat.coprime_primes hp Nat.prime_two).mpr hp_ne2)
  have hsub : ∀ a b, b ≤ a → p ∣ 2 ^ a - 1 → p ∣ 2 ^ b - 1 → p ∣ 2 ^ (a - b) - 1 := by
    intro a b hba ha hb
    have e : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]
    have h1 := Nat.mul_sub_one (2 ^ (a - b)) (2 ^ b)
    have hu := hpos2 (a - b)
    have hw := hpos2 b
    have hdvd : p ∣ 2 ^ (a - b) * (2 ^ b - 1) := Dvd.dvd.mul_left hb _
    rw [e] at ha
    have h2 := Nat.dvd_sub ha hdvd
    have hle : 2 ^ (a - b) ≤ 2 ^ (a - b) * 2 ^ b := Nat.le_mul_of_pos_right _ hw
    have hx : 2 ^ (a - b) * 2 ^ b - 1 - 2 ^ (a - b) * (2 ^ b - 1) = 2 ^ (a - b) - 1 := by
      rw [h1]; omega
    rwa [hx] at h2
  have hmul : ∀ q a b, b * q ≤ a → p ∣ 2 ^ a - 1 → p ∣ 2 ^ b - 1 → p ∣ 2 ^ (a - b * q) - 1 := by
    intro q
    induction q with
    | zero => intro a b _ ha _; simpa using ha
    | succ q ih =>
      intro a b hle ha hb
      rw [Nat.mul_succ] at hle
      have h1 := ih a b (by omega) ha hb
      have h2 := hsub (a - b * q) b (by omega) h1 hb
      rwa [show a - b * q - b = a - b * (q + 1) by rw [Nat.mul_succ]; omega] at h2
  have hgcd : ∀ a b, p ∣ 2 ^ a - 1 → p ∣ 2 ^ b - 1 → p ∣ 2 ^ (Nat.gcd a b) - 1 := by
    intro a b
    induction a, b using Nat.gcd.induction with
    | H0 n => intro _ hn; simpa using hn
    | H1 m n hm ih =>
      intro hm' hn'
      rw [Nat.gcd_rec]
      apply ih _ hm'
      have hdm := Nat.div_add_mod n m
      have h2 := hmul (n / m) n m (by omega) hn' hm'
      rwa [show n - m * (n / m) = n % m by omega] at h2
  obtain ⟨e, he1, hep, hpe⟩ : ∃ e, 1 ≤ e ∧ e < p ∧ p ∣ 2 ^ e - 1 := by
    have hmaps : Set.MapsTo (fun i => 2 ^ i % p) (Finset.range p : Set ℕ)
        (Finset.Icc 1 (p - 1) : Set ℕ) := by
      intro i _
      simp only [Finset.coe_Icc, Set.mem_Icc]
      have hlt := Nat.mod_lt (2 ^ i) hp.pos
      have hne : 2 ^ i % p ≠ 0 := by
        intro h0
        have h4 := Nat.dvd_of_mod_eq_zero h0
        exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))
      omega
    have hcard : (Finset.Icc 1 (p - 1)).card < (Finset.range p).card := by
      simp only [Nat.card_Icc, Finset.card_range]
      have := hp.two_le
      omega
    obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    simp only [Finset.mem_range] at hx hy
    have step : ∀ x y : ℕ, x < y → y < p → 2 ^ x % p = 2 ^ y % p →
        ∃ e, 1 ≤ e ∧ e < p ∧ p ∣ 2 ^ e - 1 := by
      intro x y h hy hf
      refine ⟨y - x, by omega, by omega, ?_⟩
      have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hf.symm)
      have e : 2 ^ y = 2 ^ x * 2 ^ (y - x) := by rw [← pow_add]; congr 1; omega
      rw [e, ← Nat.mul_sub_one] at hd
      exact (hcop x).dvd_of_dvd_mul_left hd
    rcases lt_or_gt_of_ne hxy with h | h
    · exact step x y h hy hfxy
    · exact step y x h hx hfxy.symm
  have hg := hgcd e n hpe hp2n
  have hg1 : 1 ≤ Nat.gcd e n := Nat.gcd_pos_of_pos_left _ (by omega)
  have hge : Nat.gcd e n ≤ e := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left e n)
  by_cases hg2 : Nat.gcd e n = 1
  · rw [hg2] at hg
    have h5 : p ∣ 1 := by simpa using hg
    exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
  · have hq := Nat.minFac_prime hg2
    have hqn : (Nat.gcd e n).minFac ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right e n)
    have h1 : p ≤ (Nat.gcd e n).minFac := Nat.minFac_le_of_dvd hq.two_le hqn
    have h2 : (Nat.gcd e n).minFac ≤ Nat.gcd e n := Nat.minFac_le (by omega)
    omega

end OMA.Sol387071

open OMA.Sol387071 in
theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b h
  set c := b⁻¹ * a * b with hc
  have hconj : ∀ k : ℕ, c ^ k * a * (c ^ k)⁻¹ = a ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c ^ (k + 1) * a * (c ^ (k + 1))⁻¹ = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by
        rw [pow_succ', mul_inv_rev]
        simp only [mul_assoc]
      rw [e1, ih, ← conj_pow, h, ← pow_mul]
      congr 1
      rw [pow_succ, Nat.mul_comm]
  have hcn : c ^ orderOf a = 1 := by
    have e2 : c = b⁻¹ * a * b⁻¹⁻¹ := by rw [inv_inv]
    rw [e2, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  have hn : orderOf a ∣ 2 ^ orderOf a - 1 := by
    have h1 := hconj (orderOf a)
    rw [hcn, one_mul, inv_one, mul_one] at h1
    apply orderOf_dvd_of_pow_eq_one
    have e3 : a ^ (2 ^ orderOf a) = a ^ (2 ^ orderOf a - 1) * a := by
      rw [← pow_succ]
      congr 1
      have := (Nat.one_le_two_pow : 1 ≤ 2 ^ orderOf a)
      omega
    rw [e3] at h1
    exact mul_right_cancel (h1.symm.trans (one_mul a).symm)
  have ha1 : a = 1 := orderOf_eq_one_iff.mp (key _ (orderOf_pos a) hn)
  refine ⟨ha1, fun hcl => ?_⟩
  have hz : Subgroup.zpowers b = ⊤ := by
    rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_insert_one, ← ha1]
    exact hcl
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨b, hz⟩
