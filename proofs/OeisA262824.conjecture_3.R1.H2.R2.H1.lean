import OMAReductions.R_OeisA262824_conjecture_3_R1_H2_R2

-- Credit: @joce

-- Shift the bits of the current sumset by each permitted next summand.
private def addSummands (base : ℕ) (summand : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => addSummands base summand k ||| (base <<< summand k)

private theorem addSummands_sound {base : ℕ} {summand : ℕ → ℕ} {k n : ℕ}
    (h : (addSummands base summand k).testBit n = true) :
    ∃ i, ∃ a, base.testBit a = true ∧ n = a + summand i := by
  induction k with
  | zero => simp [addSummands] at h
  | succ k ih =>
    simp only [addSummands, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hold | ⟨hle, hb⟩
    · exact ih hold
    · exact ⟨k, n - summand k, hb, by omega⟩

private def squares := addSummands 1 (fun i => i ^ 2) 90
private def withCubes := addSummands squares (fun i => i ^ 3) 20
private def withDoubleCubes := addSummands withCubes (fun i => 2 * i ^ 3) 16
private def allSums := addSummands withDoubleCubes (fun i => 3 * i ^ 4) 4

-- The 3,001 bits starting at position 5,000 are all set.
set_option maxRecDepth 4096 in
private theorem covered : (allSums >>> 5000) % 2 ^ 3001 = 2 ^ 3001 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA262824_conjecture_3_R1_H2_R2.H1 := by
  intro n hlo hhi
  have hoffset : n - 5000 < 3001 := by omega
  have hindex : 5000 + (n - 5000) = n := by omega
  have hbit := congrArg (fun b : ℕ => b.testBit (n - 5000)) covered
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hoffset,
    decide_true, Bool.true_and, Nat.testBit_shiftRight, hindex] at hbit
  obtain ⟨z, a, ha, hza⟩ := addSummands_sound (base := withDoubleCubes) hbit
  obtain ⟨y, b, hb, hyb⟩ := addSummands_sound (base := withCubes) ha
  obtain ⟨x, c, hc, hxc⟩ := addSummands_sound (base := squares) hb
  obtain ⟨w, d, hd, hwd⟩ := addSummands_sound (base := 1) hc
  have hd0 : d = 0 := by
    have hh : ((2 : ℕ) ^ 0).testBit d = true := hd
    exact (of_decide_eq_true ((Nat.testBit_two_pow (n := 0) (m := d)) ▸ hh)).symm
  exact ⟨w, x, y, z, by omega⟩
