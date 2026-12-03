import OMAStatements.S_mo_202788
import Mathlib

theorem OMA.W274.kzero {F : Type} [Field F] [Fintype F] (q : ℕ) (hc : Fintype.card F = 2 ^ q)
    (h3 : ¬ 3 ∣ q) (z : F) (hz : z ^ 4 + z ^ 2 + z = 0) : z = 0 := by
  have h2 : (2 : F) = 0 := by
    have h := Nat.cast_card_eq_zero F
    rw [hc] at h
    push_cast at h
    by_contra hn
    exact pow_ne_zero q hn h
  by_contra hne
  have hA : z ^ 3 + z + 1 = 0 := by
    have : z * (z ^ 3 + z + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact h
  have h8 : z ^ 8 = z := by
    linear_combination (z ^ 5 - z ^ 3 - z ^ 2 + z + 2) * hA - (2 * z + 1) * h2
  have hq : z ^ (2 ^ q) = z := by
    rw [← hc]; exact FiniteField.pow_card z
  have hk : ∀ k : ℕ, z ^ (2 ^ (3 * k)) = z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : 2 ^ (3 * (k + 1)) = 2 ^ (3 * k) * 8 := by ring
      rw [this, pow_mul, ih, h8]
  have hz2 : z ^ 2 = z := by
    have hmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod with h | h
    · have e : q = 3 * (q / 3) + 1 := by omega
      have : 2 ^ q = 2 ^ (3 * (q / 3)) * 2 := by
        conv_lhs => rw [e]
        ring
      rw [this, pow_mul, hk] at hq
      exact hq
    · have e : q = 3 * (q / 3) + 2 := by omega
      have : 2 ^ q = 2 ^ (3 * (q / 3)) * 4 := by
        conv_lhs => rw [e]
        ring
      rw [this, pow_mul, hk] at hq
      calc z ^ 2 = (z ^ 4) ^ 2 := by rw [hq]
        _ = z ^ 8 := by ring
        _ = z := h8
  have : (1 : F) = 0 := by
    linear_combination hA - (z + 1) * hz2 - z * h2
  exact one_ne_zero this

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hc
  have h2 : (2 : F) = 0 := by
    have h := Nat.cast_card_eq_zero F
    rw [hc] at h
    push_cast at h
    by_contra hn
    exact pow_ne_zero q hn h
  have hadd : ∀ x y : F, (x + y) ^ 4 + (x + y) ^ 2 + (x + y)
      = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) := by
    intro x y
    linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + x * y) * h2
  refine ⟨hadd, fun h3 => ?_⟩
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  simp only at hxy
  have hz : (x + y) ^ 4 + (x + y) ^ 2 + (x + y) = 0 := by
    rw [hadd, hxy]
    linear_combination (y ^ 4 + y ^ 2 + y) * h2
  have := OMA.W274.kzero q hc h3 (x + y) hz
  linear_combination this - y * h2
