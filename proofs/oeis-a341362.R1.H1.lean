import OMAReductions.R_oeis_a341362_R1
import Mathlib

-- Step oeis-a341362.R1.H1: every start below 1000 reaches 1 within 178 steps (Boolean reachability check run by the kernel).

namespace OMAHelp_rb
def reachB (f : ℕ → ℕ) (tgt : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == tgt
  | k + 1, x => x == tgt || reachB f tgt k (f x)
lemma reachB_spec (f : ℕ → ℕ) (tgt : ℕ) : ∀ k x, reachB f tgt k x = true → ∃ t, f^[t] x = tgt := by
  intro k
  induction k with
  | zero => intro x h; exact ⟨0, by simpa [reachB] using h⟩
  | succ k ih =>
    intro x h
    simp only [reachB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih (f x) h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
end OMAHelp_rb

open OMAHelp_rb in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a341362_R1.H1 := by
  have key : ∀ n < 1000, 1 ≤ n → reachB OMA.S_oeis_a341362.collatz 1 180 n = true := by decide +kernel
  intro n h1 hn
  exact reachB_spec _ _ _ _ (key n hn h1)
