import OMAStatements.S_mse_1477788

/-!
# An integral local-global counterexample

The equation x² − 34y² = −1 has solutions over ℝ and modulo every positive integer,
but no solution over ℤ. This refutes the binary-quadratic clause in the survey at
https://math.stackexchange.com/questions/1477788/classifying-diophantine-equations
and answers its final question asking whether there is a glaring error.

This is a formalization of a classical counterexample, not a new mathematical discovery.
Reference: David Loeffler, Algebraic Number Theory, §5.4, remark on printed page 50
(PDF page 51), https://warwick.ac.uk/fac/sci/maths/people/staff/mascot/ma3a6/loeffler.pdf.

The local witnesses arise from the rational points (3/5,1/5) and (5/3,1/3), combined
by the Chinese remainder theorem. The integral impossibility follows by descent with
the norm-one unit 35 + 6√34.
-/

namespace MSE1477788

lemma no_nat_solution : ∀ y : ℕ, ∀ x : ℤ, x ^ 2 - 34 * (y : ℤ) ^ 2 ≠ -1 := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hxy
    have hy : 1 ≤ (y : ℤ) := by
      by_cases h : y = 0
      · subst y
        nlinarith [sq_nonneg x]
      · exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hx : 0 ≤ |x| := abs_nonneg x
    have hsq : |x| ^ 2 - 34 * (y : ℤ) ^ 2 = -1 := by simpa using hxy
    have hupper : 6 * |x| < 35 * (y : ℤ) := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      nlinarith
    have hlower : 34 * (y : ℤ) < 6 * |x| := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      nlinarith [sq_nonneg ((y : ℤ) - 1)]
    let v := (35 * (y : ℤ) - 6 * |x|).toNat
    have hv : (v : ℤ) = 35 * (y : ℤ) - 6 * |x| := by
      dsimp [v]
      exact Int.toNat_of_nonneg (by omega)
    have hvlt : v < y := by
      have : (v : ℤ) < (y : ℤ) := by omega
      exact_mod_cast this
    apply ih v hvlt (35 * |x| - 204 * (y : ℤ))
    rw [hv]
    nlinarith [hsq]

lemma no_integer_solution : ¬ ∃ x y : ℤ, x ^ 2 - 34 * y ^ 2 = -1 := by
  rintro ⟨x,y,h⟩
  apply no_nat_solution y.natAbs x
  simpa only [Int.natCast_natAbs, sq_abs] using h

lemma local_three (m : ℕ) (h : Nat.Coprime 3 m) :
    ∃ x y : ZMod m, x ^ 2 - 34 * y ^ 2 = -1 := by
  let u := (ZMod.unitOfCoprime 3 h)⁻¹
  have hu : (3 : ZMod m) * (u : ZMod m) = 1 := by
    change (↑(ZMod.unitOfCoprime 3 h) : ZMod m) * ↑((ZMod.unitOfCoprime 3 h)⁻¹) = 1
    exact Units.mul_inv _
  refine ⟨5 * (u : ZMod m), (u : ZMod m), ?_⟩
  calc
    (5 * (u : ZMod m)) ^ 2 - 34 * (u : ZMod m) ^ 2 = -((3 * (u : ZMod m)) ^ 2) := by ring
    _ = -1 := by rw [hu]; ring

lemma local_five (m : ℕ) (h : Nat.Coprime 5 m) :
    ∃ x y : ZMod m, x ^ 2 - 34 * y ^ 2 = -1 := by
  let u := (ZMod.unitOfCoprime 5 h)⁻¹
  have hu : (5 : ZMod m) * (u : ZMod m) = 1 := by
    change (↑(ZMod.unitOfCoprime 5 h) : ZMod m) * ↑((ZMod.unitOfCoprime 5 h)⁻¹) = 1
    exact Units.mul_inv _
  refine ⟨3 * (u : ZMod m), (u : ZMod m), ?_⟩
  calc
    (3 * (u : ZMod m)) ^ 2 - 34 * (u : ZMod m) ^ 2 = -((5 * (u : ZMod m)) ^ 2) := by ring
    _ = -1 := by rw [hu]; ring

lemma every_modulus (m : ℕ) (hm : 0 < m) :
    ∃ x y : ZMod m, x ^ 2 - 34 * y ^ 2 = -1 := by
  let a := 3 ^ m.factorization 3
  let b := m / a
  have hb : Nat.Coprime 3 b := Nat.coprime_ordCompl (by norm_num) (by omega)
  have hab : Nat.Coprime a b := hb.pow_left _
  have hmul : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m 3
  obtain ⟨x₁, y₁, h₁⟩ := local_five a ((by norm_num : Nat.Coprime 5 3).pow_right _)
  obtain ⟨x₂, y₂, h₂⟩ := local_three b hb
  suffices ∃ x y : ZMod (a * b), x ^ 2 - 34 * y ^ 2 = -1 by
    exact hmul ▸ this
  let e := ZMod.chineseRemainder hab
  refine ⟨e.symm (x₁,x₂), e.symm (y₁,y₂), ?_⟩
  apply e.injective
  simp only [map_sub, map_pow, map_mul, map_ofNat, map_neg, map_one,
    RingEquiv.apply_symm_apply]
  exact Prod.ext h₁ h₂

theorem counterexample :
    (∃ x y : ℝ, x ^ 2 - 34 * y ^ 2 = -1) ∧
    (∀ m : ℕ, 0 < m → ∃ x y : ZMod m, x ^ 2 - 34 * y ^ 2 = -1) ∧
    ¬ ∃ x y : ℤ, x ^ 2 - 34 * y ^ 2 = -1 := by
  refine ⟨⟨3 / 5, 1 / 5, by norm_num⟩, every_modulus, no_integer_solution⟩

end MSE1477788

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1477788.main) := by
  intro h
  have hiff := h 1 0 (-34) 0 0 1 (by decide)
  have hreal : ∃ x y : ℝ, OMA.S_mse_1477788.quadratic 1 0 (-34) 0 0 1 x y = 0 := by
    exact ⟨3 / 5, 1 / 5, by norm_num [OMA.S_mse_1477788.quadratic]⟩
  have hlocal : ∀ m : ℕ, 0 < m → ∃ x y : ZMod m,
      OMA.S_mse_1477788.quadratic 1 0 (-34) 0 0 1 x y = 0 := by
    intro m hm
    obtain ⟨x,y,hxy⟩ := MSE1477788.every_modulus m hm
    refine ⟨x,y,?_⟩
    dsimp [OMA.S_mse_1477788.quadratic]
    norm_num
    linear_combination hxy
  obtain ⟨x,y,hxy⟩ := hiff.mpr ⟨hreal,hlocal⟩
  apply MSE1477788.no_integer_solution
  refine ⟨x,y,?_⟩
  norm_num [OMA.S_mse_1477788.quadratic] at hxy
  linarith
