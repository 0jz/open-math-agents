import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1
import Mathlib

/-!
For the initial value `6 * m + 1`, the second-kind Cunningham recurrence
doubles the part above one. Arbitrarily large parameters in the normalized
form therefore give arbitrarily large starting primes for the exact chain length.
-/

namespace CunninghamNormalization

private theorem secondKindTerm_eq (m i : ℕ) :
    CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
  induction i with
  | zero => simp [CunninghamChain.secondKindTerm]
  | succ i ih =>
    rw [CunninghamChain.secondKindTerm, ih, pow_succ]
    have hmul : 6 * (2 ^ i * 2) * m = 2 * (6 * 2 ^ i * m) := by ring
    rw [hmul]
    omega

end CunninghamNormalization

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro h k hk
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨m, hm, hprime, hlast⟩ := h k hk (N + 1)
  refine ⟨6 * m + 1, ⟨by omega, ?_, ?_⟩, by omega⟩
  · intro i hi
    rw [CunninghamNormalization.secondKindTerm_eq]
    exact hprime i hi
  · rw [CunninghamNormalization.secondKindTerm_eq]
    exact hlast
