import OMAStatements.S_mo_393061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393061.main := by
  intro m a hm ha
  haveI : NeZero m := ⟨hm.ne'⟩
  refine (Nat.infinite_setOfPred_prime_and_eq_mod ((ZMod.isUnit_iff_coprime a m).mpr ha)).mono ?_
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  exact ⟨h1, (ZMod.natCast_eq_natCast_iff p a m).mp h2⟩
