import OMAStatements.S_mo_126366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp ha
  have hc : a.Coprime p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).2 ha)
  have := Nat.ModEq.pow_totient hc
  rwa [Nat.totient_prime hp] at this
