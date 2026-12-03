import OMAReductions.R_Erdos400_erdos_400_parts_i_R1_H2_R1

open Nat Finset Filter
open scoped Asymptotics Topology Classical

namespace OMA.E400H1

theorem tend (S : ℕ → ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, 2 ≤ X ∧ ∀ x : ℕ, X ≤ x →
      (m : ℝ) * (S x : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ)) :
    Tendsto (fun x : ℕ => (S x : ℝ) / (x * Real.log x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨X, hX2, hX⟩ := h (m + 1) (by omega)
  refine ⟨X, fun x hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast le_trans hX2 hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hpos : (0 : ℝ) < x * Real.log x := mul_pos (by linarith) hlog
  have h1 := hX x hx
  push_cast at h1
  have hnn : (0 : ℝ) ≤ (S x : ℝ) / (x * Real.log x) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hpos]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h4 : (S x : ℝ) ≤ (1 / ((m : ℝ) + 1)) * (x * Real.log x) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm1]; linarith
  calc _ ≤ (1 / ((m : ℝ) + 1)) * (x * Real.log x) := h4
    _ < ε * (x * Real.log x) := by gcongr

end OMA.E400H1

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_i_R1_H2_R1.H1 := by
  intro h k hk
  have h' := h k hk
  simp only at h' ⊢
  have := OMA.E400H1.tend _ h'
  simpa [Nat.cast_sum] using this
