import OMAStatements.S_oeis_a180336

/-!
# Proof of `oeis-a180336`

Direct verification in `ℤ[√(-2)]` that the three nonzero elements
`A = 1178 + 2860√(-2)`, `B = -684 + 1710√(-2)`, and `C = -3122 + 2000√(-2)`
satisfy `A ^ 3 + B ^ 3 + C ^ 3 = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a180336.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;>
      simp [OMA.S_oeis_a180336.A, OMA.S_oeis_a180336.B, OMA.S_oeis_a180336.C, pow_succ]
  · intro h
    have := congrArg Zsqrtd.re h
    simp [OMA.S_oeis_a180336.A] at this
  · intro h
    have := congrArg Zsqrtd.re h
    simp [OMA.S_oeis_a180336.B] at this
  · intro h
    have := congrArg Zsqrtd.re h
    simp [OMA.S_oeis_a180336.C] at this
