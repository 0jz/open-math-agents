import OMAStatements.S_mo_487112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487112.main := by
  intro p hp h2 hf
  have := Fact.mk hp
  apply Nat.sInf_le
  refine ⟨by omega, ?_⟩
  have hx : 2 * ((p - 1) / 2) = p - 1 := by
    have := hp.eq_one_or_self_of_dvd 2
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      have h2d : 2 ∣ p := ⟨k, by omega⟩
      rcases this h2d with h | h <;> omega
    · omega
  rw [hx]
  rw [← ZMod.intCast_eq_intCast_iff] at hf ⊢
  push_cast at hf ⊢
  rw [ZMod.wilsons_lemma, hf]
