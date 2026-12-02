import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Card

/-! # Arbitrarily many swapped-quadratic-form prime friends
Source: https://mathoverflow.net/questions/66816
Second conjecture. Each friend may have its own coefficient n > 1. -/
namespace OMA.S_mo_66816_Friends

def IsFriend (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧
    ∃ x y n : ℕ, 1 < n ∧ p = x ^ 2 + n * y ^ 2 ∧ q = y ^ 2 + n * x ^ 2

theorem main (k : ℕ) :
    ∃ p : ℕ, p.Prime ∧ ∃ s : Finset ℕ, k ≤ s.card ∧ ∀ q ∈ s, IsFriend p q := by
  sorry

end OMA.S_mo_66816_Friends
