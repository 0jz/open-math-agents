import OMAStatements.S_mo_234100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  constructor
  · intro B hB hex
    obtain ⟨a, ha1, haB, haz⟩ := hex
    have hap : a < p := lt_of_le_of_lt haB hB
    have hnot : ¬ (p ∣ a) := by
      intro hdiv
      obtain ⟨k, hk⟩ := hdiv
      have hpa : p ≤ a := by
        by_cases hk0 : k = 0
        · subst k
          omega
        · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          rw [hk]
          nlinarith [Nat.le_mul_of_pos_left p hkpos]
      exact (Nat.not_le_of_lt hap) hpa
    have hdiv : p ∣ a := (CharP.cast_eq_zero_iff (ZMod p) p a).mp haz
    exact hnot hdiv
  · constructor
    · exact ZMod.natCast_self p
    · intro h
      have h' : (1 : ZMod p) = 0 := h
      have hd : p ∣ 1 := (CharP.cast_eq_zero_iff (ZMod p) p 1).mp (by simpa using h')
      obtain ⟨k, hk⟩ := hd
      by_cases hk0 : k = 0
      · subst k
        simp at hk
      · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        nlinarith [Nat.le_mul_of_pos_left p hkpos]
