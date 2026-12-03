import OMAStatements.S_arxiv_2209_05389

namespace OMA.P_arxiv_2209_05389

open OMA.S_arxiv_2209_05389

theorem solution : ∀ (N : ℕ) (s q lam A B C D : ℝ), 1 ≤ N → 0 < s → s ≤ 1 →
    2 + 4 * s / N < q → (N - 2 * s) * q < 2 * N →
    0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D →
    A + B = lam * C + D →
    (N - 2 * s) * A + (N + 2) * B = N * lam * C + 2 * N / q * D →
    s * A = B + (q - 2) / (2 * q) * N * D ∧
    2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D ∧
    0 < kexp N s q ∧
    Φ lam q A B C D = (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C ∧
    - (1 + kexp N s q) * lam / 2 * C ≤ Φ lam q A B C D := by
  intro N s q lam A B C D hN hs hs1 hq1 hq2 hA hB hC hD heq1 heq2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hqpos : 0 < q := by
    have : 0 < 4 * s / N := div_pos (by linarith) hNpos
    linarith
  have hnum : 0 < (q - 2) * N - 4 * s := by
    have hmul : (2 + 4 * s / N) * N < q * N := mul_lt_mul_of_pos_right hq1 hNpos
    have h4 : 4 * s / N * N = 4 * s := div_mul_cancel₀ _ hNpos.ne'
    linarith
  have hden : 0 < 2 * N - (N - 2 * s) * q := by linarith
  have hkpos : 0 < kexp N s q := div_pos hnum hden
  have hpart1 : s * A = B + (q - 2) / (2 * q) * N * D := by
    have hdiff : 2 * s * A - 2 * B = (N - 2 * N / q) * D := by
      linear_combination (N : ℝ) * heq1 - heq2
    field_simp [hqpos.ne'] at hdiff ⊢
    linarith
  have hpart2 : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D := by
    linear_combination heq2 - ((N : ℝ) - 2 * s) * heq1
  have h1k : 1 + kexp N s q = 2 * s * (q - 2) / (2 * N - (N - 2 * s) * q) := by
    unfold kexp
    rw [one_add_div hden.ne']
    ring
  have hpart4 :
      Φ lam q A B C D = (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C := by
    have hPhi : Φ lam q A B C D = (q - 2) / (2 * q) * D := by
      unfold Φ
      rw [heq1]
      field_simp [hqpos.ne']
      ring
    rw [hPhi, h1k]
    have hpart2' : q * (2 * (1 + s) * B - 2 * s * lam * C) = (2 * N - (N - 2 * s) * q) * D := by
      have := congr_arg (fun x => q * x) hpart2
      field_simp [hqpos.ne'] at this ⊢
      linarith
    have hD_eq : D = q * (2 * (1 + s) * B - 2 * s * lam * C) / (2 * N - (N - 2 * s) * q) := by
      rw [eq_div_iff hden.ne']
      linarith
    rw [hD_eq]
    field_simp [hqpos.ne', hs.ne', hden.ne']
    try ring
  refine ⟨hpart1, hpart2, hkpos, hpart4, ?_⟩
  rw [hpart4]
  have hterm : 0 ≤ (1 + s) / (2 * s) * (1 + kexp N s q) * B := by positivity
  linarith

end OMA.P_arxiv_2209_05389

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := OMA.P_arxiv_2209_05389.solution
