import OMAStatements.S_oeis_a252594

open Finset Filter Topology OMA.S_oeis_a252594

namespace OMA

def rootSet252594 (n : ℕ) := (range n).filter (fun k => 0 < k ∧ k ^ n % n = 1)

lemma rootMem252594 {n k : ℕ} : k ∈ rootSet252594 n ↔ k < n ∧ 0 < k ∧ k ^ n % n = 1 := by
  simp [rootSet252594]

lemma rootOdd252594 {n k : ℕ} (hn : 2 ∣ n) (hk : k ∈ rootSet252594 n) : k % 2 = 1 := by
  obtain ⟨hkn, _, h⟩ := rootMem252594.mp hk
  have hm : Nat.ModEq n (k ^ n) 1 := by
    change k ^ n % n = 1 % n
    rw [h, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hm2 := hm.of_dvd hn
  by_contra hbad
  have hz : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
  have hzn : 2 ∣ k ^ n := dvd_pow hz (by omega)
  have hh := Nat.mod_eq_zero_of_dvd hzn
  change k ^ n % 2 = 1 % 2 at hm2
  omega

lemma rootOpp252594 {n k : ℕ} (hn : n % 2 = 1) (hk : k ∈ rootSet252594 n) : n - k ∉ rootSet252594 n := by
  intro ho
  obtain ⟨hkn, hkp, h⟩ := rootMem252594.mp hk
  obtain ⟨_, _, h'⟩ := rootMem252594.mp ho
  have h1 : 1 < n := by omega
  have eq1 : Int.ModEq (n : ℤ) ((k : ℤ) ^ n) 1 := by
    apply Int.natCast_modEq_iff.mpr
    change k ^ n % n = 1 % n
    rw [h, Nat.mod_eq_of_lt h1]
  have eq2 : Int.ModEq (n : ℤ) (((n - k : ℕ) : ℤ) ^ n) 1 := by
    apply Int.natCast_modEq_iff.mpr
    change (n - k) ^ n % n = 1 % n
    rw [h', Nat.mod_eq_of_lt h1]
  have eq3 : Int.ModEq (n : ℤ) (((n - k : ℕ) : ℤ)) (-(k : ℤ)) := by
    rw [Nat.cast_sub hkn.le]
    have hz : Int.ModEq (n : ℤ) (n : ℤ) 0 := by simp [Int.ModEq]
    simpa using hz.sub (Int.ModEq.refl (k : ℤ))
  have ho' : Odd n := ⟨n / 2, by omega⟩
  have he := (eq3.pow n).symm.trans eq2
  rw [ho'.neg_pow] at he
  have hm := eq1.neg.symm.trans he
  have hd : (n : ℤ) ∣ (2 : ℤ) := by
    simpa using (Int.modEq_iff_dvd.mp hm)
  have hb := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) hd
  omega

lemma roots_upper252594 (n : ℕ) : 2 * countRoots n ≤ n := by
  change 2 * (rootSet252594 n).card ≤ n
  by_cases he : 2 ∣ n
  · have hb : (rootSet252594 n).card ≤ (range (n / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun k : ℕ => k / 2)
      · intro k hk
        have hkn := (rootMem252594.mp hk).1
        change k / 2 ∈ range (n / 2)
        rw [mem_range]
        omega
      · intro x hx y hy hxy
        change x ∈ rootSet252594 n at hx
        change y ∈ rootSet252594 n at hy
        have hx' := rootOdd252594 he hx
        have hy' := rootOdd252594 he hy
        change x / 2 = y / 2 at hxy
        omega
    rw [card_range] at hb
    omega
  · have hn : n % 2 = 1 := by omega
    let s := rootSet252594 n
    let t := s.image (fun k => n - k)
    have hcard : t.card = s.card := by
      apply Finset.card_image_iff.mpr
      intro x hx y hy hxy
      change x ∈ rootSet252594 n at hx
      change y ∈ rootSet252594 n at hy
      change n - x = n - y at hxy
      have hx' := (rootMem252594.mp hx).1
      have hy' := (rootMem252594.mp hy).1
      omega
    have hd : Disjoint s t := by
      apply Finset.disjoint_left.mpr
      intro x hx ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      exact rootOpp252594 hn hk hx
    have hsub : s ∪ t ⊆ range n := by
      intro x hx
      rcases Finset.mem_union.mp hx with hs | ht
      · exact Finset.mem_range.mpr (rootMem252594.mp hs).1
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hkn, hkp, _⟩ := rootMem252594.mp hk
        rw [mem_range]
        omega
    have hb := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hcard, Finset.card_range] at hb
    change 2 * s.card ≤ n
    omega

lemma roots_pow_lower252594 (a : ℕ) : 2 ^ a ≤ countRoots (2 ^ (a + 1)) := by
  change 2 ^ a ≤ (rootSet252594 (2 ^ (a + 1))).card
  rw [← Finset.card_range (2 ^ a)]
  apply Finset.card_le_card_of_injOn (fun k : ℕ => 2 * k + 1)
  · intro j hj
    have hj' : j < 2 ^ a := Finset.mem_range.mp hj
    change 2 * j + 1 ∈ rootSet252594 (2 ^ (a + 1))
    have hpow : (2 : ℕ) ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    have hpos : 0 < (2 : ℕ) ^ a := by positivity
    have hn : 1 < (2 : ℕ) ^ (a + 1) := by omega
    have hcop : (2 * j + 1).Coprime (2 ^ (a + 1)) :=
      (Nat.coprime_two_right.mpr ⟨j, by omega⟩).pow_right _
    have htot : Nat.totient (2 ^ (a + 1)) = 2 ^ a := by
      simpa using Nat.totient_prime_pow_succ Nat.prime_two a
    have he := Nat.pow_totient_mod_eq_one hn hcop
    rw [htot] at he
    refine rootMem252594.mpr ⟨by omega, by omega, ?_⟩
    have hexp : (2 * j + 1) ^ (2 ^ (a + 1)) = ((2 * j + 1) ^ (2 ^ a)) ^ 2 := by
      rw [hpow, pow_mul]
    rw [hexp, Nat.pow_mod, he]
    simpa using Nat.mod_eq_of_lt hn
  · intro x _ y _ h
    change 2 * x + 1 = 2 * y + 1 at h
    omega

lemma roots_record252594 (a : ℕ) : IsRecord (2 ^ (a + 1)) := by
  refine ⟨by positivity, ?_⟩
  intro m _ hm
  have hlow := roots_pow_lower252594 a
  have hup := roots_upper252594 m
  rw [pow_succ] at hm
  omega

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252594.main) := by
  intro h
  change Tendsto (fun n : ℕ => (countRoots n : ℝ) / n) (atTop ⊓ 𝓟 {n | IsRecord n}) (𝓝 (5 / 12 : ℝ)) at h
  have hh : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n | IsRecord n}, (countRoots n : ℝ) / n < 1 / 2 :=
    h.eventually_lt_const (by norm_num : (5 / 12 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_inf_principal.mp hh)
  have hp : N + 1 < (2 : ℕ) ^ (N + 1) := Nat.lt_pow_self (by decide : 1 < 2)
  have hpow : N ≤ 2 ^ (N + 1) := by omega
  have hlt := hN _ hpow (OMA.roots_record252594 N)
  have hn : (0 : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) := by positivity
  have hl := (div_lt_iff₀ hn).mp hlt
  have hb : ((2 ^ N : ℕ) : ℝ) ≤ (countRoots (2 ^ (N + 1)) : ℝ) := by
    exact_mod_cast OMA.roots_pow_lower252594 N
  have he : ((2 ^ (N + 1) : ℕ) : ℝ) = ((2 ^ N : ℕ) : ℝ) * 2 := by rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  linarith