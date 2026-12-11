import OMAReductions.R_oeis_a343950_R1_H2_R1

-- Reduction of oeis-a343950.R1.H2.R1.H2.
-- Credit: @woud420

namespace OMA.R_oeis_a343950_R1_H2_R1_H2_R1

lemma quadratic_family (t : ℕ) :
    ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < 40 * t ^ 2 + 64 * t + 35 ∧
      (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
      d * (2 * (40 * t ^ 2 + 64 * t + 35) + d) =
        4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z) := by
  refine ⟨2, 4 * t + 3, 1, 0, by omega, by omega, ?_, Or.inl (by norm_num), ?_⟩
  · nlinarith
  · ring

lemma quadratic_family_seven (t : ℕ) :
    ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < 40 * t ^ 2 + 24 * t + 39 ∧
      (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
      d * (2 * (40 * t ^ 2 + 24 * t + 39) + d) =
        4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z) := by
  refine ⟨4, 4 * t + 1, 1, 1, by omega, by omega, ?_, Or.inl (by norm_num), ?_⟩
  · nlinarith
  · ring

theorem quadratic_family_seven_strictMono : StrictMono (fun t : ℕ => 40 * t ^ 2 + 24 * t + 39) := by
  intro a b hab
  have hs : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
  nlinarith

theorem quadratic_family_seven_infinite :
    Set.Infinite (Set.range (fun t : ℕ => 40 * t ^ 2 + 24 * t + 39)) :=
  Set.infinite_range_of_injective quadratic_family_seven_strictMono.injective

theorem quadratic_family_strictMono : StrictMono (fun t : ℕ => 40 * t ^ 2 + 64 * t + 35) := by
  intro a b hab
  have hs : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
  nlinarith

theorem quadratic_family_infinite :
    Set.Infinite (Set.range (fun t : ℕ => 40 * t ^ 2 + 64 * t + 35)) :=
  Set.infinite_range_of_injective quadratic_family_strictMono.injective

lemma odd_divisor_nine (a k : ℕ) (ha : a % 2 = 1)
    (hd : a ∣ 9 * (2 ^ k) ^ 2) : a = 1 ∨ a = 3 ∨ a = 9 := by
  have hc : a.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha)
  have hcp : a.Coprime ((2 ^ k) ^ 2) := (hc.pow_right k).pow_right 2
  have h9 : a ∣ 9 := hcp.dvd_of_dvd_mul_right hd
  have ha9 : a ≤ 9 := Nat.le_of_dvd (by decide) h9
  interval_cases a <;> norm_num at *

theorem family_nondiagonal (t : ℕ) :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧
      (40 * t ^ 2 + 64 * t + 35) + a = 4 * 2 ^ k + b) := by
  rintro ⟨k, a, b, hab, hprod, heq⟩
  by_cases hk : k < 2
  · have ha : a ≤ 6 := by
      interval_cases k <;> norm_num at * <;> nlinarith
    interval_cases k <;> norm_num at * <;>
      interval_cases a <;> norm_num at * <;>
      by_cases ht : t = 0 <;> simp_all <;> omega
  · have hk2 : 2 ≤ k := by omega
    have h4 : 4 ∣ 2 ^ k := by
      change 2 ^ 2 ∣ 2 ^ k
      exact Nat.pow_dvd_pow 2 hk2
    obtain ⟨u, hu⟩ := h4
    have h16 : 16 ∣ (2 ^ k) ^ 2 := by
      rw [hu]
      refine ⟨u ^ 2, ?_⟩
      ring
    have hpar : (t ^ 2) % 2 = t % 2 := by
      rw [Nat.pow_mod]
      have ht : t % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : t % 2 <;> norm_num [h]
    have hm : (40 * t ^ 2 + 64 * t + 35) % 16 = 3 ∨
        (40 * t ^ 2 + 64 * t + 35) % 16 = 11 := by omega
    have hab16 : 16 ∣ a * b := by rw [hprod]; exact dvd_mul_of_dvd_right h16 9
    have hodd : a % 2 = 1 ∨ b % 2 = 1 := by omega
    rcases hodd with ha | hb
    · have ha9 := odd_divisor_nine a k ha ⟨b, hprod.symm⟩
      have hd : (a * b) % 16 = 0 := Nat.mod_eq_zero_of_dvd hab16
      rcases ha9 with rfl | rfl | rfl <;> norm_num at * <;> omega
    · have hb9 := odd_divisor_nine b k hb ⟨a, by simpa [Nat.mul_comm] using hprod.symm⟩
      rcases hb9 with rfl | rfl | rfl <;> norm_num at * <;> nlinarith

theorem family_seven_subfamily_nondiagonal (t : ℕ) :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧
      (640 * t ^ 2 + 96 * t + 39) + a = 4 * 2 ^ k + b) := by
  rintro ⟨k, a, b, hab, hprod, heq⟩
  by_cases hk : k < 3
  · have ha : a ≤ 12 := by
      interval_cases k <;> norm_num at * <;> nlinarith
    interval_cases k <;> norm_num at * <;>
      interval_cases a <;> norm_num at * <;>
      by_cases ht : t = 0 <;> simp_all <;> omega
  · have hk2 : 3 ≤ k := by omega
    have h4 : 8 ∣ 2 ^ k := by
      change 2 ^ 3 ∣ 2 ^ k
      exact Nat.pow_dvd_pow 2 hk2
    obtain ⟨u, hu⟩ := h4
    have h16 : 32 ∣ (2 ^ k) ^ 2 := by
      rw [hu]
      refine ⟨2 * u ^ 2, ?_⟩
      ring
    have hm : (640 * t ^ 2 + 96 * t + 39) % 32 = 7 := by omega
    have hab16 : 32 ∣ a * b := by rw [hprod]; exact dvd_mul_of_dvd_right h16 9
    have hodd : a % 2 = 1 ∨ b % 2 = 1 := by omega
    rcases hodd with ha | hb
    · have ha9 := odd_divisor_nine a k ha ⟨b, hprod.symm⟩
      have hd : (a * b) % 32 = 0 := Nat.mod_eq_zero_of_dvd hab16
      rcases ha9 with rfl | rfl | rfl <;> norm_num at * <;> omega
    · have hb9 := odd_divisor_nine b k hb ⟨a, by simpa [Nat.mul_comm] using hprod.symm⟩
      rcases hb9 with rfl | rfl | rfl <;> norm_num at * <;> nlinarith


theorem seven_subfamily_strictMono : StrictMono (fun t : ℕ => 640 * t ^ 2 + 96 * t + 39) := by
  intro a b hab
  have hs : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
  nlinarith

theorem seven_subfamily_infinite :
    Set.Infinite (Set.range (fun t : ℕ => 640 * t ^ 2 + 96 * t + 39)) :=
  Set.infinite_range_of_injective seven_subfamily_strictMono.injective

theorem non_diagonal_three_infinite :
    Set.Infinite {n : ℕ |
      7 < n ∧ n % 8 = 3 ∧
      ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) ∧
      ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
        (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
        d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)} := by
  apply quadratic_family_infinite.mono
  rintro n ⟨t, rfl⟩
  dsimp only
  refine ⟨by nlinarith, by omega, family_nondiagonal t, quadratic_family t⟩

theorem non_diagonal_seven_infinite :
    Set.Infinite {n : ℕ |
      7 < n ∧ n % 8 = 7 ∧
      ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) ∧
      ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
        (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
        d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)} := by
  apply seven_subfamily_infinite.mono
  rintro n ⟨t, rfl⟩
  dsimp only
  refine ⟨by nlinarith, by omega, family_seven_subfamily_nondiagonal t, ?_⟩
  have h := quadratic_family_seven (4 * t)
  have heq : 40 * (4 * t) ^ 2 + 24 * (4 * t) + 39 = 640 * t ^ 2 + 96 * t + 39 := by ring
  rwa [heq] at h

def H1 : Prop := ∀ n : ℕ, 7 < n → n % 8 = 3 →
  ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) →
  ¬ (∃ t : ℕ, n = 40 * t ^ 2 + 64 * t + 35) →
  ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
    (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
    d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)

def H2 : Prop := ∀ n : ℕ, 7 < n → n % 8 = 7 →
  ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ n + a = 4 * 2 ^ k + b) →
  ¬ (∃ t : ℕ, n = 40 * t ^ 2 + 24 * t + 39) →
  ∃ y z d k : ℕ, 0 < y ∧ 0 < z ∧ y + z < n ∧
    (y = 2 ^ (k + 1) ∨ z = 2 ^ (k + 1)) ∧
    d * (2 * n + d) = 4 * y ^ 2 + 5 * z ^ 2 + 2 * d * (y + z)

theorem main : H1 → H2 → OMA.R_oeis_a343950_R1_H2_R1.H2 := by
  intro h1 h2 n hn hmod hdiag
  by_cases hfamily : ∃ t : ℕ, n = 40 * t ^ 2 + 64 * t + 35
  · obtain ⟨t, rfl⟩ := hfamily
    exact quadratic_family t
  · by_cases hfamily7 : ∃ t : ℕ, n = 40 * t ^ 2 + 24 * t + 39
    · obtain ⟨t, rfl⟩ := hfamily7
      exact quadratic_family_seven t
    · have hmod8 : n % 8 = 3 ∨ n % 8 = 7 := by omega
      rcases hmod8 with h3 | h7
      · exact h1 n hn h3 hdiag hfamily
      · exact h2 n hn h7 hdiag hfamily7

end OMA.R_oeis_a343950_R1_H2_R1_H2_R1
