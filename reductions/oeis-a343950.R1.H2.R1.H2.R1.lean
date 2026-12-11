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

theorem thirtyfive_nondiagonal :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ 35 + a = 4 * 2 ^ k + b) := by
  rintro ⟨k, a, b, hab, hprod, heq⟩
  have hp : 2 ^ k < 9 := by omega
  have hk : k < 4 := by
    by_contra hn
    have hk4 : 4 ≤ k := by omega
    have hpow : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
    norm_num at hpow
    omega
  interval_cases k <;> norm_num at *
  all_goals
    have ha : a ≤ 24 := by nlinarith
    interval_cases a <;> norm_num at * <;> nlinarith


theorem thirtynine_nondiagonal :
    ¬ (∃ k a b : ℕ, a < b ∧ a * b = 9 * (2 ^ k) ^ 2 ∧ 39 + a = 4 * 2 ^ k + b) := by
  rintro ⟨k, a, b, hab, hprod, heq⟩
  have hp : 2 ^ k < 10 := by omega
  have hk : k < 4 := by
    by_contra hn
    have hk4 : 4 ≤ k := by omega
    have hpow : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
    norm_num at hpow
    omega
  interval_cases k <;> norm_num at *
  all_goals
    have ha : a ≤ 24 := by nlinarith
    interval_cases a <;> norm_num at * <;> nlinarith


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
