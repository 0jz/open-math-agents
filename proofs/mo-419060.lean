import OMAStatements.S_mo_419060
import Mathlib

namespace OMA.S_mo_419060

open Matrix

private lemma exists_small_nonzero (K : Type) [NontriviallyNormedField K] {r : ℝ} (hr : 0 < r) :
    ∃ c : K, c ≠ 0 ∧ ‖c‖ < r := by
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm K (1 / r)
  have hx_pos : 0 < ‖x‖ := lt_trans (div_pos zero_lt_one hr) hx
  have hx_ne : x ≠ 0 := norm_pos_iff.1 hx_pos
  refine ⟨x⁻¹, inv_ne_zero hx_ne, ?_⟩
  rw [norm_inv, inv_lt_comm₀ hx_pos hr]
  simpa [one_div] using hx

private lemma not_separable_mul_self {K : Type} [Field K] (P : Polynomial K)
    (hnu : ¬ IsUnit P) : ¬ (P * P).Separable := by
  intro hsep
  obtain ⟨a, b, hab⟩ := hsep
  have hderiv : Polynomial.derivative (P * P) =
      P * Polynomial.derivative P + P * Polynomial.derivative P := by
    rw [Polynomial.derivative_mul]
    ring
  rw [hderiv] at hab
  have hmul : P * (a * P + b * (Polynomial.derivative P + Polynomial.derivative P)) = 1 := by
    rw [← hab]
    ring
  exact hnu (isUnit_iff_exists_inv.2 ⟨_, hmul⟩)

private theorem w_main :
    (∀ (K : Type) [NontriviallyNormedField K] [CharZero K] (n : ℕ)
      (U : Set (Matrix (Fin n) (Fin n) K)), IsOpen U → 1 ∈ U →
      ∃ d : Fin n → K, diagonal d ∈ U ∧ (diagonal d).det ≠ 0 ∧
        (diagonal d).charpoly.Separable) ∧
    (∀ (K : Type) [Field K] (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) K,
      ¬ (fromBlocks A 0 0 A).charpoly.Separable) := by
  constructor
  · intro K _ _ n U hUopen h1U
    have hcont_diag : Continuous (diagonal : (Fin n → K) → Matrix (Fin n) (Fin n) K) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      by_cases hij : i = j
      · subst hij
        simpa [diagonal] using (continuous_apply i : Continuous fun d : Fin n → K => d i)
      · simpa [diagonal, hij] using (continuous_const : Continuous fun _ : Fin n → K => (0 : K))
    have hopen_pre : IsOpen ((diagonal : (Fin n → K) → Matrix (Fin n) (Fin n) K) ⁻¹' U) :=
      hUopen.preimage hcont_diag
    have h1_pre : (fun _ : Fin n => (1 : K)) ∈
        (diagonal : (Fin n → K) → Matrix (Fin n) (Fin n) K) ⁻¹' U := by
      simpa [Set.mem_preimage, diagonal_one] using h1U
    rw [Metric.isOpen_iff] at hopen_pre
    obtain ⟨ε, hε, hball⟩ := hopen_pre (fun _ => 1) h1_pre
    let bound : ℝ := min ε 1 / ((n : ℝ) + 1)
    have hbound_pos : 0 < bound := div_pos (lt_min hε zero_lt_one) (by positivity)
    obtain ⟨c, hc_ne, hc_norm⟩ := exists_small_nonzero K hbound_pos
    let d : Fin n → K := fun i => 1 + ((i : ℕ) : K) * c
    have hd_sub : ∀ i : Fin n, ‖d i - 1‖ < min ε 1 := by
      intro i
      have h1 : d i - 1 = ((i : ℕ) : K) * c := by simp [d]
      rw [h1, norm_mul]
      have hni : ‖((i : ℕ) : K)‖ ≤ (i : ℕ) := by
        induction (i : ℕ) with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, Nat.cast_succ]
          calc
            ‖(k : K) + 1‖ ≤ ‖(k : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
            _ ≤ (k : ℝ) + 1 := by rw [norm_one]; linarith
      have hi_le : ((i : ℕ) : ℝ) < (n : ℝ) + 1 := by
        have : (i : ℕ) < n := i.isLt
        exact_mod_cast (by omega : (i : ℕ) < n + 1)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc
        ‖((i : ℕ) : K)‖ * ‖c‖ ≤ ((i : ℕ) : ℝ) * ‖c‖ :=
          mul_le_mul_of_nonneg_right hni (norm_nonneg c)
        _ ≤ ((n : ℝ) + 1) * ‖c‖ :=
          mul_le_mul_of_nonneg_right hi_le.le (norm_nonneg c)
        _ < ((n : ℝ) + 1) * bound := mul_lt_mul_of_pos_left hc_norm hn1_pos
        _ = min ε 1 := by dsimp [bound]; field_simp [hn1_pos.ne']
    have hdiag_mem : diagonal d ∈ U := by
      have hd_ball : d ∈ Metric.ball (fun _ : Fin n => (1 : K)) ε := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
        intro i
        exact lt_of_lt_of_le (hd_sub i) (min_le_left _ _)
      exact hball hd_ball
    have hdet_ne : (diagonal d).det ≠ 0 := by
      rw [det_diagonal, Finset.prod_ne_zero_iff]
      intro i _ hdi0
      have hlt := lt_of_lt_of_le (hd_sub i) (min_le_right _ _)
      rw [hdi0, zero_sub, norm_neg, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hsep : (diagonal d).charpoly.Separable := by
      rw [charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff']
      intro i _ j _ hfeq
      have hmul : ((i : ℕ) : K) * c = ((j : ℕ) : K) * c := add_left_cancel hfeq
      have hnat : ((i : ℕ) : K) = ((j : ℕ) : K) := mul_right_cancel₀ hc_ne hmul
      exact Fin.ext (Nat.cast_injective hnat)
    exact ⟨d, hdiag_mem, hdet_ne, hsep⟩
  · intro K _ n hn A hsep
    rw [charpoly_fromBlocks_zero₁₂] at hsep
    have hdeg : A.charpoly.natDegree = n := by simp [A.charpoly_natDegree_eq_dim]
    have hnu : ¬ IsUnit A.charpoly := by
      intro hu
      have h0 : A.charpoly.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    exact not_separable_mul_self A.charpoly hnu hsep

end OMA.S_mo_419060

theorem OMA.solution : type_of% @OMA.S_mo_419060.main := OMA.S_mo_419060.w_main
