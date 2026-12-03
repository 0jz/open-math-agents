import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1
import Mathlib

/-!
Every primorial grows by a factor of at least two when one more prime is included.
In particular, unbounded indices with a prime predecessor give unbounded Kummer primes.
-/

namespace PrimorialNormalization

private theorem index_add_one_le_primorial (n : ℕ) : n + 1 ≤ Nat.kthPrimorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.kthPrimorial_succ]
    have hstep := Nat.mul_le_mul ih (Nat.prime_nth_prime n).two_le
    omega

end PrimorialNormalization

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, _, hp⟩ := h (N + 1)
  have hp' : (Nat.kthPrimorial n - 1).Prime := by
    simpa only [Nat.kthPrimorial] using hp
  have hprimorial := PrimorialNormalization.index_add_one_le_primorial n
  exact ⟨Nat.kthPrimorial n - 1, ⟨hp', n, by omega⟩, by omega⟩
