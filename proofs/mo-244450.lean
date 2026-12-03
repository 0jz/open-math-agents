import OMAStatements.S_mo_244450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244450.main := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h : ([47, 59, 71] : List ℕ).Perm (Nat.primeFactorsList 196883) := by
    apply Nat.primeFactorsList_unique
    · norm_num
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
  exact (h.eq_of_pairwise' (r := (· ≤ ·)) (by decide) (Nat.primeFactorsList_sorted _).pairwise).symm
