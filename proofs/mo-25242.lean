import OMAStatements.S_mo_25242
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25242.main) := by
  rintro ⟨r, hr, M, h⟩
  have hc : r / ((M : ℝ) + 2) ≠ 0 := by positivity
  let a : Fin (M + 1) ↪ ℂ := ⟨fun i => ((r / ((M : ℝ) + 2) * ((i : ℕ) : ℝ) : ℝ) : ℂ), by
    intro i j hij
    have h1 : r / ((M : ℝ) + 2) * ((i : ℕ) : ℝ) = r / ((M : ℝ) + 2) * ((j : ℕ) : ℝ) :=
      Complex.ofReal_injective hij
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hc h1))⟩
  have ha : ∀ i, ‖a i‖ < r := by
    intro i
    show ‖((r / ((M : ℝ) + 2) * ((i : ℕ) : ℝ) : ℝ) : ℂ)‖ < r
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h1 : ((i : ℕ) : ℝ) < (M : ℝ) + 1 := by exact_mod_cast i.isLt
    exact mul_lt_mul_of_pos_left (by linarith) hr
  obtain ⟨H, hH⟩ : ∃ H : ℂ × ℂ → ℂ × ℂ, H = fun p => (-p.1 + ∏ i, (p.1 - a i), 0) := ⟨_, rfl⟩
  have hHa : ∀ p, AnalyticAt ℂ H p := by
    intro p
    rw [hH]
    exact AnalyticAt.prod ((analyticAt_fst.neg).add (Finset.analyticAt_fun_prod _
      (fun i _ => analyticAt_fst.sub analyticAt_const))) analyticAt_const
  have hz : OMA.S_mo_25242.zeros (fun p => (p.1, 0) + H p) r =
      ⋃ i, OMA.S_mo_25242.slice r (a i) := by
    ext p
    simp only [OMA.S_mo_25242.zeros, OMA.S_mo_25242.slice, Set.mem_ofPred_eq, Set.mem_iUnion, hH]
    have key : ((p.1, (0 : ℂ)) + (-p.1 + ∏ i, (p.1 - a i), (0 : ℂ)) = 0) ↔ ∃ i, p.1 = a i := by
      rw [Prod.mk_add_mk, Prod.mk_eq_zero]
      simp [Finset.prod_eq_zero_iff, sub_eq_zero]
    rw [key]
    constructor
    · rintro ⟨_, h2, i, hi⟩
      exact ⟨i, hi, h2⟩
    · rintro ⟨i, hi, h2⟩
      exact ⟨by rw [hi]; exact ha i, h2, i, hi⟩
  have h3 := h H hHa (M + 1) a ha hz
  omega
