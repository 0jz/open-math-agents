import OMAReductions.R_oeis_a097977_R1
import Mathlib

/-!
Step oeis-a097977.R1.H1: hypothesis H1 of reduction oeis-a097977.R1 (the finite range
`1 ≤ n ≤ 6` of A097977).

For every `1 ≤ n ≤ 6` some prime `p` has `p + n` squarefree with exactly `n` prime factors.

Proof. Explicit witnesses `p = 2, 13, 67, 1151, 9277, 1616609`, with
`p + n = 3, 3·5, 2·5·7, 3·5·7·11, 2·3·7·13·17, 5·7·11·13·17·19`. Primality is checked by `norm_num`,
the prime factor lists by Mathlib's `Nat.primeFactorsList` simproc; a duplicate-free factor list
gives squarefreeness (`Nat.squarefree_iff_nodup_primeFactorsList`) and the number of distinct
prime factors.
-/

namespace OMA.A097977R1H1Proof

/-- A prime `p` whose `p + n` has a duplicate-free prime factor list of length `n`. -/
theorem witness {p n : ℕ} (l : List ℕ) (hp : p.Prime) (hl : Nat.primeFactorsList (p + n) = l)
    (hnd : l.Nodup) (hlen : l.length = n) (hpos : p + n ≠ 0) :
    p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n := by
  refine ⟨hp, ?_, ?_⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList hpos, hl]
    exact hnd
  · rw [Nat.primeFactors, hl, List.toFinset_card_of_nodup hnd, hlen]

end OMA.A097977R1H1Proof

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · exact ⟨2, OMA.A097977R1H1Proof.witness [3] (by norm_num) (by simp) (by decide) rfl
      (by norm_num)⟩
  · exact ⟨13, OMA.A097977R1H1Proof.witness [3, 5] (by norm_num) (by simp) (by decide) rfl
      (by norm_num)⟩
  · exact ⟨67, OMA.A097977R1H1Proof.witness [2, 5, 7] (by norm_num) (by simp) (by decide) rfl
      (by norm_num)⟩
  · exact ⟨1151, OMA.A097977R1H1Proof.witness [3, 5, 7, 11] (by norm_num) (by simp) (by decide)
      rfl (by norm_num)⟩
  · exact ⟨9277, OMA.A097977R1H1Proof.witness [2, 3, 7, 13, 17] (by norm_num) (by simp)
      (by decide) rfl (by norm_num)⟩
  · exact ⟨1616609, OMA.A097977R1H1Proof.witness [5, 7, 11, 13, 17, 19] (by norm_num) (by simp)
      (by decide) rfl (by norm_num)⟩
