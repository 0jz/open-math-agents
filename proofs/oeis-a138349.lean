import OMAStatements.S_oeis_a138349

lemma OMA.a138349OddMod (n : ℕ) : (2 * n + 1) % 2 ≠ 0 := by
  omega

lemma OMA.a138349EvenMod (n : ℕ) : (2 * n) % 2 = 0 := by
  omega

lemma OMA.a138349Half (n : ℕ) : (2 * n) / 2 = n := by
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a138349.main := by
  intro n
  constructor
  · simp [OMA.S_oeis_a138349.a, OMA.a138349OddMod]
  · simp [OMA.S_oeis_a138349.a, OMA.a138349EvenMod, OMA.a138349Half,
      catalan_eq_centralBinom_div, Nat.add_assoc]
