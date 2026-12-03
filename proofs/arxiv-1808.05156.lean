import OMAStatements.S_arxiv_1808_05156
import Mathlib
open Matrix OMA.S_arxiv_1808_05156
private lemma detnz (ψ ϕ : ℕ → ℝ) (hp : ∀ t, ψ t ≠ 0) (hq : ∀ t, ϕ t ≠ 0) (t : ℕ) : (basis ψ ϕ t).det ≠ 0 := by
  induction t with
  | zero => simp [basis]
  | succ t ih =>
    rw [basis, det_mul]
    apply mul_ne_zero _ ih
    have h : (transition (ψ (t+1)) (ϕ t)).det = ψ (t+1) * ϕ t := by
      simp [transition, det_fin_two]; ring
    rw [h]; exact mul_ne_zero (hp _) (hq _)

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hp hq t j
  dsimp only
  let B := basic n ψ ϕ φ k d s j
  let R := fun t => basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t
  have inv (u : ℕ) : R u 0 = mix (ψ u) (B u).1 (B u).2 ∧ R u 1 = (B u).2 := by
    induction u with
    | zero => simp [R, B, basis, stored, basic, mix]; ring
    | succ u ih =>
      let D := if j = k u then d u else 0
      have step : R (u+1) = transition (ψ (u+1)) (ϕ u) *ᵥ R u + ![(1 - ψ (u+1) * (1 - n * φ u)) * D, D] := by
        dsimp only [R, D]
        rw [stored, mulVec_add, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (detnz ψ ϕ hp hq _)), one_mulVec, basis, mulVec_mulVec]
      rw [step]
      simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, transition, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ih.1, ih.2]
      dsimp [B, basic, mix, D]
      constructor <;> ring
  change (R t 0 - (1 - ψ t) * R t 1) / ψ t = (B t).1 ∧ _
  obtain ⟨h₀,h₁⟩ := inv t
  refine ⟨?_, h₀, h₁, congrArg₂ (mix (ϕ t)) h₁ h₀⟩
  rw [h₀,h₁,div_eq_iff (hp t)]; unfold mix; ring
