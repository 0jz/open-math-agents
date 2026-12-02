import OMAStatements.S_mo_126366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp ha
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : Nat.Coprime a p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr ha))
  have := Nat.ModEq.pow_totient hc
  rwa [Nat.totient_prime hp] at this
