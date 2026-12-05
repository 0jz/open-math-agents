import OMAStatements.S_mo_258499
import Mathlib

namespace Aux258499
open OMA.S_mo_258499

lemma mass_sum (k : ℕ) (p : ℝ) : ∑ j ∈ Finset.range (k + 1), binomialMass k j p = 1 := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ k)
  simp only [Polynomial.eval_finset_sum, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X] at h
  rw [← h]
  rfl

lemma mass_mean (k : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (k + 1), binomialMass k j p * (j : ℝ) = k * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ k)
  simp only [Polynomial.eval_finset_sum, bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  unfold binomialMass
  ring

lemma expect_lin (n k : ℕ) (p q A B D : ℝ) :
    trainingExpectation n k p q (fun j l => A + B * (j : ℝ) + D * (l : ℝ)) =
      A + B * (k * p) + D * (((n - k : ℕ) : ℝ) * q) := by
  unfold trainingExpectation
  have e : ∀ j l : ℕ, binomialMass k j p * binomialMass (n - k) l q *
      (A + B * (j : ℝ) + D * (l : ℝ)) =
      A * (binomialMass k j p * binomialMass (n - k) l q) +
      B * ((binomialMass k j p * (j : ℝ)) * binomialMass (n - k) l q) +
      D * (binomialMass k j p * (binomialMass (n - k) l q * (l : ℝ))) := by
    intro j l
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mass_sum, mass_mean]
  ring

lemma expect_congr (n k : ℕ) (p q : ℝ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ j l, j ≤ k → l ≤ n - k → f j l = g j l) :
    trainingExpectation n k p q f = trainingExpectation n k p q g := by
  unfold trainingExpectation
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  rw [h j l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]

lemma coin_lin (c x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : coinLoss c x = c + (1 - 2 * c) * x := by
  unfold coinLoss
  rw [abs_of_nonpos (by linarith : x - 1 ≤ 0), abs_of_nonneg h0]
  ring

lemma pooled_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z = (z * p + (1 - z) * q) +
      (1 - 2 * (z * p + (1 - z) * q)) * ((k * p + (n - k) * q) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : pooledRisk n k p q z = trainingExpectation n k p q
      (fun j l => (z * p + (1 - z) * q) +
        ((1 - 2 * (z * p + (1 - z) * q)) / n) * (j : ℝ) +
        ((1 - 2 * (z * p + (1 - z) * q)) / n) * (l : ℝ)) := by
    unfold pooledRisk
    apply expect_congr
    intro j l hj hl
    beta_reduce
    have hjl : ((j + l : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : j + l ≤ n)
    rw [coin_lin _ _ (by positivity) ((div_le_one hn).mpr hjl)]
    push_cast
    ring
  rw [h1, expect_lin, Nat.cast_sub hkn.le]
  ring

lemma selector_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    selectorRisk n k p q z =
      z * (p + (1 - 2 * p) * p) + (1 - z) * (q + (1 - 2 * q) * q) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk' : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hk0 : (k : ℝ) ≠ 0 := hk'.ne'
  have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := hnk'.ne'
  have h1 : selectorRisk n k p q z = trainingExpectation n k p q
      (fun j l => (z * p + (1 - z) * q) +
        (z * (1 - 2 * p) / k) * (j : ℝ) +
        ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ)) * (l : ℝ)) := by
    unfold selectorRisk
    apply expect_congr
    intro j l hj hl
    beta_reduce
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    have hl' : (l : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hl
    rw [coin_lin _ _ (by positivity) ((div_le_one hk').mpr hj'),
      coin_lin _ _ (by positivity) ((div_le_one hnk').mpr hl')]
    ring
  rw [h1, expect_lin]
  field_simp
  ring

lemma diff_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z - selectorRisk n k p q z =
      2 * z * (1 - z) * (p - q) ^ 2 +
        ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [pooled_eq n k hk hkn, selector_eq n k hk hkn]
  field_simp
  ring

lemma neg_case (a : ℝ) (h0 : 0 < a) (h1 : a < 1 / 2) : a ^ 2 * (a - 1 / 2) < 0 :=
  mul_neg_of_pos_of_neg (pow_pos h0 2) (by linarith)

end Aux258499

theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  refine ⟨fun n k hk hkn p q z _ _ _ => Aux258499.diff_eq n k hk hkn p q z, ?_⟩
  intro n k hk hkn
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hκ0 : 0 < (k : ℝ) / n := div_pos hk' hn
  have hκ1 : (k : ℝ) / n < 1 := (div_lt_one hn).mpr hkn'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, _, q, _, hlt⟩ h2
    have hd := Aux258499.diff_eq n k hk hkn p q (1 / 2)
    have hκ : (k : ℝ) / n = 1 / 2 := by
      rw [div_eq_iff hn.ne']
      have h3 : (2 * k : ℝ) = n := by exact_mod_cast h2
      linarith
    rw [hκ] at hd
    have hd' : OMA.S_mo_258499.pooledRisk n k p q (1 / 2) -
        OMA.S_mo_258499.selectorRisk n k p q (1 / 2) = 1 / 2 * (p - q) ^ 2 := by
      rw [hd]
      ring
    have h4 := sq_nonneg (p - q)
    linarith
  · intro h2
    rcases lt_or_gt_of_ne h2 with h | h
    · have hκ : (k : ℝ) / n < 1 / 2 := by
        rw [div_lt_iff₀ hn]
        have h3 : (2 * k : ℝ) < n := by exact_mod_cast h
        linarith
      refine ⟨1 / 2 - (k : ℝ) / n, ⟨by linarith, by linarith⟩, 0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
      have hd := Aux258499.diff_eq n k hk hkn (1 / 2 - (k : ℝ) / n) 0 (1 / 2)
      have hd' : OMA.S_mo_258499.pooledRisk n k (1 / 2 - (k : ℝ) / n) 0 (1 / 2) -
          OMA.S_mo_258499.selectorRisk n k (1 / 2 - (k : ℝ) / n) 0 (1 / 2) =
          (1 / 2 - (k : ℝ) / n) ^ 2 * ((1 / 2 - (k : ℝ) / n) - 1 / 2) := by
        rw [hd]
        ring
      have h4 := Aux258499.neg_case (1 / 2 - (k : ℝ) / n) (by linarith) (by linarith)
      linarith
    · have hκ : 1 / 2 < (k : ℝ) / n := by
        rw [lt_div_iff₀ hn]
        have h3 : (n : ℝ) < 2 * k := by exact_mod_cast h
        linarith
      refine ⟨0, ⟨le_refl 0, zero_le_one⟩, (k : ℝ) / n - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hd := Aux258499.diff_eq n k hk hkn 0 ((k : ℝ) / n - 1 / 2) (1 / 2)
      have hd' : OMA.S_mo_258499.pooledRisk n k 0 ((k : ℝ) / n - 1 / 2) (1 / 2) -
          OMA.S_mo_258499.selectorRisk n k 0 ((k : ℝ) / n - 1 / 2) (1 / 2) =
          ((k : ℝ) / n - 1 / 2) ^ 2 * (((k : ℝ) / n - 1 / 2) - 1 / 2) := by
        rw [hd]
        ring
      have h4 := Aux258499.neg_case ((k : ℝ) / n - 1 / 2) (by linarith) (by linarith)
      linarith
  · refine ⟨1, ⟨zero_le_one, le_refl 1⟩, 0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    have hd := Aux258499.diff_eq n k hk hkn 1 0 (1 / 2)
    have hd' : OMA.S_mo_258499.pooledRisk n k 1 0 (1 / 2) -
        OMA.S_mo_258499.selectorRisk n k 1 0 (1 / 2) = 1 / 2 := by
      rw [hd]
      ring
    linarith
