import OMAStatements.S_mo_402900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm h
  have key : ∀ q s : ℕ, q.Prime → s ∈ OMA.S_mo_402900.offsets → 1 ≤ s → q ≤ 7 → q ∣ m + s →
      False := by
    intro q s hq hs hs1 hq7 hd
    have h1 := (Nat.prime_dvd_prime_iff_eq hq (h s hs)).mp hd
    omega
  have p7 : Nat.Prime 7 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hne
    exact key 2 1 Nat.prime_two (by decide) (by norm_num) (by norm_num) (by omega)
  · have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · exact (key 3 33 Nat.prime_three (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact h3
    · exact (key 3 1 Nat.prime_three (by decide) (by norm_num) (by norm_num) (by omega)).elim
  · have h5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    rcases h5 with h5 | h5 | h5 | h5 | h5
    · exact (key 5 235 Nat.prime_five (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact (key 5 39 Nat.prime_five (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact (key 5 33 Nat.prime_five (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact h5
    · exact (key 5 1 Nat.prime_five (by decide) (by norm_num) (by norm_num) (by omega)).elim
  · have h7 : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨
        m % 7 = 6 := by omega
    rcases h7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
    · exact (key 7 63 p7 (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact h7
    · exact (key 7 33 p7 (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact (key 7 39 p7 (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact (key 7 31 p7 (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact (key 7 219 p7 (by decide) (by norm_num) (by norm_num) (by omega)).elim
    · exact (key 7 1 p7 (by decide) (by norm_num) (by norm_num) (by omega)).elim
