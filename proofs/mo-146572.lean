import OMAStatements.S_mo_146572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146572.main := by
  intro n a hn ha
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; exact one_dvd _
  rcases Nat.lt_or_ge a 2 with h' | h'
  · have : a = 1 := by omega
    subst this; simp
  set m := a ^ n - 1 with hm
  have ha4 : 4 ≤ a ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ a ^ 2 := Nat.pow_le_pow_left h' 2
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) h
  have : NeZero m := ⟨by omega⟩
  have hcop : Nat.Coprime a m := by
    have : a ^ n = m + 1 := by omega
    have h2 : Nat.Coprime (a ^ n) m := by
      rw [this]; simp
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self a (by omega)) h2
  set u := ZMod.unitOfCoprime a hcop
  have key : ∀ k, (u : ZMod m) ^ k = 1 ↔ m ∣ a ^ k - 1 := by
    intro k
    have hk : 1 ≤ a ^ k := Nat.one_le_pow _ _ (by omega)
    simp only [u, ZMod.coe_unitOfCoprime]
    rw [← Nat.cast_pow, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk]
    simp [sub_eq_zero]
  have hord : orderOf u = n := by
    rw [← orderOf_units, orderOf_eq_iff (by omega)]
    refine ⟨(key n).2 dvd_rfl, fun k hk hk0 => ?_⟩
    rw [Ne, key]
    intro hd
    have h1 : a ^ k < a ^ n := Nat.pow_lt_pow_right (by omega) hk
    have h2 : 2 ≤ a ^ k := le_trans h' (Nat.le_self_pow (by omega) a)
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [← hord, ← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card
