import OMAStatements.S_mo_445016

open Finset MvPolynomial OMA.S_mo_445016

theorem OMA.solution : type_of% @OMA.S_mo_445016.main := by
  let S : Fin 5 → Fin 5 → R := fun i j =>
    ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), X k ^ 2
  let T : R := ∑ k : Fin 5, ∑ i : Fin 5,
    ∑ j ∈ univ.filter (fun j => i < j ∧ i ≠ k ∧ j ≠ k), X k ^ 2 * (X i * X j)
  have hm : m22 = X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 3 ^ 2 +
      X 0 ^ 2 * X 4 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 3 ^ 2 + X 1 ^ 2 * X 4 ^ 2 +
      X 2 ^ 2 * X 3 ^ 2 + X 2 ^ 2 * X 4 ^ 2 + X 3 ^ 2 * X 4 ^ 2 := by
    simp [m22, Finset.sum_filter, Fin.sum_univ_five]
    ring
  have hp2 : ∀ i, pderiv i (2 : R) = 0 := fun i => by
    rw [show (2 : R) = C 2 from (map_ofNat C 2).symm, pderiv_C]
  have I1 : ∑ i, euler i (euler i m22) = 8 * m22 := by
    rw [hm]
    simp [euler, Fin.sum_univ_five, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      hp2]
    ring
  have I2 : ∀ i j : Fin 5, i < j →
      (X i + X j) * (euler i m22 - euler j m22) = (X i - X j) * (2 * ((X i + X j) ^ 2 * S i j)) := by
    intro i j hij
    rw [hm]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [S, euler, Finset.sum_filter, Fin.sum_univ_five, Derivation.leibniz,
        Derivation.leibniz_pow, pderiv_X, Pi.single_apply] <;> ring
  have I3 : ∑ i : Fin 5, ∑ j ∈ univ.filter (fun j => i < j), 2 * ((X i + X j) ^ 2 * S i j) =
      2 * (6 * m22 + 2 * T) := by
    rw [hm]
    simp [S, T, Finset.sum_filter, Fin.sum_univ_five]
    ring
  have hiff : ∀ s : Fin 5 →₀ ℕ, s = exponent211 ↔
      s 0 = 2 ∧ s 1 = 1 ∧ s 2 = 1 ∧ s 3 = 0 ∧ s 4 = 0 := by
    intro s
    constructor
    · rintro rfl
      simp [exponent211, Finsupp.single_apply]
    · rintro ⟨h0, h1, h2, h3, h4⟩
      ext x
      fin_cases x <;> simp [exponent211, Finsupp.single_apply, h0, h1, h2, h3, h4]
  have hc2 : ∀ a b : Fin 5, coeff exponent211 (X a ^ 2 * X b ^ 2 : R) =
      if Finsupp.single a 2 + Finsupp.single b 2 = exponent211 then 1 else 0 := by
    intro a b
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, coeff_monomial, mul_one]
  have hc3 : ∀ k a b : Fin 5, coeff exponent211 (X k ^ 2 * (X a * X b) : R) =
      if Finsupp.single k 2 + (Finsupp.single a 1 + Finsupp.single b 1) = exponent211
      then 1 else 0 := by
    intro k a b
    rw [X_pow_eq_monomial, X, X, monomial_mul, monomial_mul, coeff_monomial, mul_one,
      mul_one]
  have hm0 : coeff exponent211 m22 = 0 := by
    rw [hm]
    simp only [coeff_add, hc2, hiff]
    simp [Finsupp.single_apply]
  have hT1 : coeff exponent211 T = 1 := by
    simp only [T, coeff_sum, Finset.sum_filter, Fin.sum_univ_five]
    simp
    simp only [hc3, hiff]
    simp [Finsupp.single_apply]
  intro α
  have h8 : (8 : R) = C 8 := (map_ofNat C 8).symm
  have h6 : (6 : R) = C 6 := (map_ofNat C 6).symm
  have h2 : (2 : R) = C 2 := (map_ofNat C 2).symm
  refine ⟨C (α / 2) * (8 * m22) + C (1 / 2) * (2 * (6 * m22 + 2 * T)), ?_, ?_⟩
  · have hterm : ∀ i, ∀ j ∈ univ.filter (fun j => i < j),
        algebraMap R K ((X i + X j) * (euler i m22 - euler j m22)) /
          algebraMap R K (X i - X j) =
        algebraMap R K (2 * ((X i + X j) ^ 2 * S i j)) := by
      intro i j hj
      have hij : i < j := (Finset.mem_filter.1 hj).2
      have hne : algebraMap R K (X i - X j) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).2
          (sub_ne_zero.2 fun h => hij.ne (X_injective h))
      rw [I2 i j hij, map_mul, mul_div_cancel_left₀ _ hne]
    unfold hamiltonian
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (hterm i)), I1]
    simp only [← map_sum, I3, ← map_mul, ← map_add]
  · rw [h8, h6, h2]
    simp only [coeff_add, coeff_C_mul, hm0, hT1]
    norm_num
