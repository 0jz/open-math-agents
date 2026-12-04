import OMAReductions.R_oeis_a078611_R1

-- Step oeis-a078611.R1.H1: hypothesis H1 of reduction oeis-a078611.R1
-- Kernel-checked Boolean search over primes p in (3, 500] for k with p - k and p + k prime.

namespace OMAHelp_oeis_a078611

def chk078 : Bool := (List.range 501).all fun p =>
  !(decide (Nat.Prime p) && decide (3 < p)) || (List.range p).any fun k =>
    decide (0 < k) && decide (Nat.Prime (p - k)) && decide (Nat.Prime (p + k))

end OMAHelp_oeis_a078611

open OMAHelp_oeis_a078611 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  show ∀ p : ℕ, p.Prime → 3 < p → p ≤ 500 → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime
  have hc : chk078 = true := by decide +kernel
  intro p h1 h2 h3
  unfold chk078 at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have := hc p (by omega)
  simp only [h1, h2, decide_true, Bool.and_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨k, hk, ⟨hk0, hk1⟩, hk2⟩ := this
  exact ⟨k, hk0, hk, hk1, hk2⟩
