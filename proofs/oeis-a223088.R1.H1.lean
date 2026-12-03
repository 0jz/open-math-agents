import OMAReductions.R_oeis_a223088_R1
import Mathlib

/-! Step H1 of oeis-a223088.R1: the first 300 terms of the trajectory of `82` under A006368 do not
return to `82`. The trajectory is followed by a recursive Boolean test `go`, checked by
`decide +kernel`, and `go_sound` turns it into a statement about the iterates `f^[i]`. -/

namespace OMA.A223088H1

open OMA.S_oeis_a223088

def go : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x => x != 82 && go k (f x)

theorem go_sound : ∀ k x, go k x = true → ∀ i, i < k → f^[i] x ≠ 82 := by
  intro k
  induction k with
  | zero => intro x _ i hi; omega
  | succ k ih =>
    intro x h i hi
    simp only [go, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases i with _ | i
    · exact h.1
    · rw [Function.iterate_succ_apply]
      exact ih (f x) h.2 i (by omega)

theorem go_ok : go 299 (f 82) = true := by
  decide +kernel

theorem step : OMA.R_oeis_a223088_R1.H1 := by
  intro n h1 h2
  have ha1 : a 1 = 82 := rfl
  rw [ha1]
  unfold a
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  rw [show i + 2 - 1 = i + 1 by omega, Function.iterate_succ_apply]
  exact go_sound 299 (f 82) go_ok i (by omega)

end OMA.A223088H1

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := OMA.A223088H1.step
