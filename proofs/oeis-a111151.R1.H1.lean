import OMAReductions.R_oeis_a111151_R1
import Mathlib.Data.Nat.Bitwise

private def spread (f : ℕ → ℕ) (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (mask <<< f x) ||| spread f mask xs

private theorem spread_bit (f : ℕ → ℕ) (mask n : ℕ) (xs : List ℕ) :
    (spread f mask xs).testBit n = true ↔
      ∃ x ∈ xs, ∃ m : ℕ, mask.testBit m = true ∧ f x + m = n := by
  induction xs with
  | nil => simp [spread]
  | cons x xs ih =>
    simp only [spread, Nat.testBit_lor, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, ih]
    constructor
    · rintro (⟨hle, hm⟩ | ⟨y, hy, m, hm, hsum⟩)
      · exact ⟨x, Or.inl rfl, n - f x, hm, by omega⟩
      · exact ⟨y, Or.inr hy, m, hm, hsum⟩
    · rintro ⟨y, (rfl | hy), m, hm, hsum⟩
      · left
        have e : n - f y = m := by omega
        exact ⟨by omega, e ▸ hm⟩
      · exact Or.inr ⟨y, hy, m, hm, hsum⟩

private theorem unit_bit (n : ℕ) : (1 : ℕ).testBit n = true ↔ n = 0 := by
  rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
  simp [eq_comm]

private def repMask : ℕ :=
  spread (· ^ 5) (spread (· ^ 4) (spread (· ^ 3) (spread (· ^ 2) 1 (List.range 548))
    (List.range 67)) (List.range 24)) (List.range 13)

private def skips : List ℕ :=
  [15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063, 1287,
    2127, 5135, 6811, 7499, 9191, 26471]

private theorem rep_bit (n : ℕ) (hn : n ≤ 300000) :
    repMask.testBit n = true ↔ ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  simp only [repMask, spread_bit, List.mem_range, unit_bit]
  constructor
  · rintro ⟨d, hd, n₁, ⟨c, hc, n₂, ⟨b, hb, n₃, ⟨a, ha, n₄, h₄, ha'⟩, hb'⟩, hc'⟩, hd'⟩
    exact ⟨a, b, c, d, by omega⟩
  · rintro ⟨a, b, c, d, h⟩
    have bound (x u e : ℕ) (hu : 300000 < u ^ e) (hx : x ^ e ≤ 300000) : x < u := by
      by_contra! ge
      exact (not_lt_of_ge ((Nat.pow_le_pow_left ge e).trans hx)) hu
    have ha := bound a 548 2 (by decide) (by omega)
    have hb := bound b 67 3 (by decide) (by omega)
    have hc := bound c 24 4 (by decide) (by omega)
    have hd := bound d 13 5 (by decide) (by omega)
    exact ⟨d, hd, a^2+b^3+c^4, ⟨c, hc, a^2+b^3, ⟨b, hb, a^2,
      ⟨a, ha, 0, rfl, by omega⟩, by omega⟩, by omega⟩, by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mask_checked :
    repMask % (2 ^ 300001) = ((2 ^ 300001) - 1) ^^^ spread id 1 skips := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a111151_R1.H1 := by
  intro n hn
  have he := congrArg (fun m : ℕ => m.testBit n) mask_checked
  have hlt : n < 300001 := by omega
  simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Bool.true_xor] at he
  have encoded : (spread id 1 skips).testBit n = true ↔ n ∈ skips := by
    simp only [spread_bit, unit_bit, id_eq]
    constructor
    · rintro ⟨x, hx, m, rfl, heq⟩
      exact (by simpa only [Nat.add_zero] using heq : x = n) ▸ hx
    · intro hn
      exact ⟨n, hn, 0, rfl, Nat.add_zero n⟩
  have matchList : n ∈ skips ↔ n ∈ ({15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839,
      879, 939, 1023, 1063, 1287, 2127, 5135, 6811, 7499, 9191, 26471} : Set ℕ) := by
    simp only [skips, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  rw [← rep_bit n hn, he, ← matchList, ← encoded]
  cases ((spread id 1 skips).testBit n) <;> decide
