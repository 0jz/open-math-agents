import OMAStatements.S_mo_219262
import Mathlib

lemma geom_identity (r : ℂ) : ∀ n : ℕ,
    (r - 1) * (∑ k ∈ Finset.range n, r ^ k) = r ^ n - 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [mul_add, ih]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  let r : ℂ := ζ ^ d
  have hrN : r ^ N = 1 := by
    dsimp [r]
    rw [← pow_mul]
    rw [Nat.mul_comm d N]
    rw [pow_mul, hN]
    simp
  have hrne : r ≠ 1 := by
    simpa [r] using hd
  have hz : (r - 1) * (∑ k ∈ Finset.range N, r ^ k) = 0 := by
    rw [geom_identity, hrN]
    ring
  have hsum : (∑ k ∈ Finset.range N, r ^ k) = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact False.elim (hrne (sub_eq_zero.mp h))
    · exact h
  simpa [r, ← pow_mul] using hsum
