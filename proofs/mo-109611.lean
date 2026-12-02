import OMAStatements.S_mo_109611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109611.main := by
  intro G _ _ _
  have hfin : Fintype G := Fintype.ofFinite G
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (Nat.card G + 1)
  refine ⟨p, hp, ?_⟩
  unfold OMA.S_mo_109611.HasCyclicSylow
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  refine ⟨P, ?_⟩
  have hnd : ¬ p ∣ Nat.card G := by
    intro h
    have := Nat.le_of_dvd Nat.card_pos h
    omega
  have h1 : Nat.card (P : Subgroup G) = 1 := by
    rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnd]
    simp
  have : Subsingleton (P : Subgroup G) := (Nat.card_eq_one_iff_unique.mp h1).1
  infer_instance

