import OMAStatements.S_mo_338256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro h
    have : NeZero n := ⟨hn.ne'⟩
    have h1 := h (Multiplicative (ZMod n)) (by simp [Fintype.card_multiplicative, ZMod.card])
      (Multiplicative.ofAdd (1 : ZMod n))
    have h2 : (m : ZMod n) = 0 := by
      have h3 : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod n)) ^ m) = 0 := by
        rw [h1]; rfl
      simpa using h3
    exact (ZMod.natCast_eq_zero_iff m n).1 h2
  · rintro ⟨k, rfl⟩ G _ _ hc g
    rw [pow_mul, ← hc, pow_card_eq_one, one_pow]
