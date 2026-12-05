import OMAStatements.S_oeis_a401524

namespace A401524Moves
open OMA.S_oeis_a401524

lemma v_double {n : ℕ} (h : 0 < n) : v₂ (2*n) = v₂ n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold v₂
  rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) (by omega : n ≠ 0), padicValNat_self, Nat.add_comm]

lemma v_odd {n : ℕ} (h : n % 2 = 1) : v₂ n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n)

lemma v_triple {n : ℕ} (h : 0 < n) : v₂ (3*n) = v₂ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change padicValNat 2 (3*n) = padicValNat 2 n
  rw [padicValNat.mul (by decide : (3 : ℕ) ≠ 0) (by omega : n ≠ 0)]
  change v₂ 3 + v₂ n = v₂ n
  rw [v_odd (by decide : 3 % 2 = 1), Nat.zero_add]

lemma double_power {n : ℕ} (h : 0 < n) :
    2*n = 2 ^ v₂ (2*n) ↔ n = 2 ^ v₂ n := by
  rw [v_double h, pow_succ]
  omega

lemma value_even {n : ℕ} (he : n % 2 = 0) :
    value n = if n = 2 ^ v₂ n then v₂ n % 2 else 1 - v₂ n % 2 := by
  simp [value, show n ≠ 1 by omega, he]

lemma value_odd {n : ℕ} (hn : 1 < n) (ho : n % 2 = 1) :
    value n = 1 + v₂ (n+1) % 2 := by
  simp [value, Nat.ne_of_gt hn, ho]

lemma even_move (n : ℕ) (hn : 0 < n) : value (2*n) = mexOne (value n) := by
  by_cases h1 : n = 1
  · subst n
    have h2 : v₂ 2 = 1 := by
      simpa only [Nat.mul_one, v_odd (by decide : 1 % 2 = 1), Nat.zero_add] using
        v_double (by decide : 0 < 1)
    change value 2 = mexOne (value 1)
    rw [value_even (by decide : 2 % 2 = 0), h2]
    decide
  rw [value_even (by omega : (2*n)%2=0)]
  simp only [double_power hn]
  rw [v_double hn]
  by_cases he : n % 2 = 0
  · rw [value_even he]
    by_cases hp : n = 2 ^ v₂ n
    · simp only [if_pos hp, mexOne]
      split <;> omega
    · simp only [if_neg hp, mexOne]
      split <;> omega
  · have ho : n % 2 = 1 := by omega
    rw [value_odd (by omega) ho, v_odd ho]
    have hp : ¬ n = (2 : ℕ) ^ (0 : ℕ) := by simpa only [pow_zero] using h1
    rw [if_neg hp, mexOne, if_neg (by omega : 1 + v₂ (n+1) % 2 ≠ 0)]

lemma odd_move (n : ℕ) (hn : 1 < n) (ho : Odd n) :
    value n = mexTwo (value (3*n+1)) (value ((3*n+1)/2)) := by
  obtain ⟨k, hk⟩ := ho
  have hpar : n % 2 = 1 := by omega
  let m := (3*n+1)/2
  have hm : 2*m = 3*n+1 := by dsimp [m]; omega
  have hm' : 1 < m := by omega
  have he : value (3*n+1) = mexOne (value m) := by
    rw [← hm]
    exact even_move m (by omega)
  rw [he]
  change value n = mexTwo (mexOne (value m)) (value m)
  rw [value_odd hn hpar]
  by_cases hp : m % 2 = 0
  · have hq : (n+1)/2 % 2 = 1 := by omega
    have hv : v₂ (n+1) = 1 := by
      calc
        v₂ (n+1) = v₂ (2*((n+1)/2)) := congrArg v₂ (by omega)
        _ = 1 := by rw [v_double (by omega), v_odd hq, Nat.zero_add]
    have hb : value m ≤ 1 := by
      rw [value_even hp]
      split <;> omega
    have hcases : value m = 0 ∨ value m = 1 := by omega
    rcases hcases with hh | hh <;> rw [hh, hv] <;> decide
  · rw [value_odd hm' (by omega)]
    have hlink : v₂ (m+1) + 1 = v₂ (n+1) := by
      calc
        v₂ (m+1) + 1 = v₂ (2*(m+1)) := (v_double (by omega)).symm
        _ = v₂ (3*(n+1)) := congrArg v₂ (by omega)
        _ = v₂ (n+1) := v_triple (by omega)
    rw [← hlink]
    by_cases h0 : v₂ (m+1) % 2 = 0
    · have h1 : (v₂ (m+1)+1) % 2 = 1 := by omega
      rw [h0, h1]
      decide
    · have h1 : v₂ (m+1) % 2 = 1 := by omega
      have h2 : (v₂ (m+1)+1) % 2 = 0 := by omega
      rw [h1, h2]
      decide

lemma value_lt (n : ℕ) : value n < 3 := by
  unfold value
  split
  · decide
  · split
    · omega
    · split <;> omega

lemma finite_factors (n : ℕ) : (factors n).Finite := by
  let F : (Fin n → Fin 3) → (Fin n → ℕ) := fun f i => (f i).val
  apply (Set.finite_range F).subset
  rintro _ ⟨s, rfl⟩
  exact ⟨fun i => ⟨value (s+1+i), value_lt _⟩, rfl⟩

end A401524Moves

open A401524Moves

theorem OMA.solution : type_of% @OMA.S_oeis_a401524.main := by
  exact ⟨by decide, even_move, odd_move, finite_factors⟩