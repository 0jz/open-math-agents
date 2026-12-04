import OMAReductions.R_oeis_a198443_R1
import Mathlib

-- Step oeis-a198443.R1.H1: for x <= 1023 the integer square root of x^5 is found by a binary search,
-- certified by the bracket s*s <= x^5 < (s+1)*(s+1), and the inequality is checked by the kernel.

namespace OMAHelp_a198443
def bs (m : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k + 1, lo => if (lo + 2 ^ k) * (lo + 2 ^ k) ≤ m then bs m k (lo + 2 ^ k) else bs m k lo
def fs (m : ℕ) : ℕ := bs m 26 0
end OMAHelp_a198443

open OMA.S_oeis_a198443 OMAHelp_a198443 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a198443_R1.H1 := by
  have key : ∀ i < 31, ∀ x < 1024, xs.getD i 0 ≤ x →
      fs (x ^ 5) * fs (x ^ 5) ≤ x ^ 5 ∧ x ^ 5 < (fs (x ^ 5) + 1) * (fs (x ^ 5) + 1) ∧
      ds.getD i 0 + x ^ 5 ≤ (fs (x ^ 5) + 1) ^ 2 := by
    decide +kernel
  intro i hi x hx h1023
  obtain ⟨h1, h2, h3⟩ := key i hi x (by omega) hx
  have e : fs (x ^ 5) = Nat.sqrt (x ^ 5) := Nat.eq_sqrt.2 ⟨h1, h2⟩
  rw [← e]
  exact h3
