import OMAStatements.S_mo_401426
import Mathlib
theorem OMA.h1_401426 (n : ℕ) (x : Fin n → ℝ) :
    OMA.S_mo_401426.deletedProductSum x
      = Polynomial.derivative (∏ j : Fin n, (Polynomial.X - Polynomial.C (x j))) := by
  unfold OMA.S_mo_401426.deletedProductSum
  rw [Polynomial.derivative_prod_finset]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem OMA.h2_401426 (n : ℕ) (x : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    (OMA.S_mo_401426.deletedProductSum x).coeff i =
      (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * OMA.S_mo_401426.elementarySum x (n - (i + 1)) := by
  rw [OMA.h1_401426, Polynomial.coeff_derivative]
  have hp : (∏ j : Fin n, (Polynomial.X - Polynomial.C (x j)))
      = ((Finset.univ.val.map x).map (fun t => Polynomial.X - Polynomial.C t)).prod := by
    rw [Multiset.map_map]
    rfl
  have hcard : Multiset.card (Finset.univ.val.map x) = n := by simp
  rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; omega), hcard]
  unfold OMA.S_mo_401426.elementarySum
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x hn
  refine ⟨fun i hi => OMA.h2_401426 n x i hi, ?_, ?_⟩
  · intro k hk
    have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
    unfold OMA.S_mo_401426.elementarySum OMA.S_mo_401426.powerSum
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    simp [MvPolynomial.psum]
  · intro i hi
    show (0 ≤ (OMA.S_mo_401426.deletedProductSum x).coeff (i + 1) ^ 2
        - 4 * (OMA.S_mo_401426.deletedProductSum x).coeff i
          * (OMA.S_mo_401426.deletedProductSum x).coeff (i + 2)) ↔
      4 * (i + 1 : ℝ) * (i + 3 : ℝ) * OMA.S_mo_401426.elementarySum x (n - (i + 3) + 2)
          * OMA.S_mo_401426.elementarySum x (n - (i + 3))
        ≤ (i + 2 : ℝ) ^ 2 * OMA.S_mo_401426.elementarySum x (n - (i + 3) + 1) ^ 2
    rw [OMA.h2_401426 n x i (by omega), OMA.h2_401426 n x (i + 1) (by omega),
      OMA.h2_401426 n x (i + 2) (by omega)]
    have e0 : n - (i + 1) = n - (i + 3) + 2 := by omega
    have e1 : n - (i + 1 + 1) = n - (i + 3) + 1 := by omega
    have e2 : n - (i + 2 + 1) = n - (i + 3) := by omega
    rw [e0, e1, e2]
    generalize n - (i + 3) = k
    have hs : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    have hc : (((i + 1 : ℕ) : ℝ) + 1) * (-1) ^ (k + 1) * OMA.S_mo_401426.elementarySum x (k + 1)
        = -(((i : ℝ) + 2) * (-1) ^ k * OMA.S_mo_401426.elementarySum x (k + 1)) := by
      push_cast
      ring
    have hc2 : ((i : ℝ) + 1) * (-1) ^ (k + 2) * OMA.S_mo_401426.elementarySum x (k + 2)
        = (((i : ℝ) + 1) * (-1) ^ k * OMA.S_mo_401426.elementarySum x (k + 2)) := by
      ring
    have hc3 : (((i + 2 : ℕ) : ℝ) + 1) * (-1) ^ k * OMA.S_mo_401426.elementarySum x k
        = (((i : ℝ) + 3) * (-1) ^ k * OMA.S_mo_401426.elementarySum x k) := by
      push_cast
      ring
    rw [hc, hc2, hc3]
    have key : (-(((i : ℝ) + 2) * (-1) ^ k * OMA.S_mo_401426.elementarySum x (k + 1))) ^ 2
        - 4 * (((i : ℝ) + 1) * (-1) ^ k * OMA.S_mo_401426.elementarySum x (k + 2))
          * (((i : ℝ) + 3) * (-1) ^ k * OMA.S_mo_401426.elementarySum x k)
        = (i + 2 : ℝ) ^ 2 * OMA.S_mo_401426.elementarySum x (k + 1) ^ 2
          - 4 * (i + 1 : ℝ) * (i + 3 : ℝ) * OMA.S_mo_401426.elementarySum x (k + 2)
            * OMA.S_mo_401426.elementarySum x k := by
      linear_combination ((i + 2 : ℝ) ^ 2 * OMA.S_mo_401426.elementarySum x (k + 1) ^ 2
          - 4 * (i + 1 : ℝ) * (i + 3 : ℝ) * OMA.S_mo_401426.elementarySum x (k + 2)
            * OMA.S_mo_401426.elementarySum x k) * hs
    rw [key]
    exact sub_nonneg
