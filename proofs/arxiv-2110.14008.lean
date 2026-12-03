import OMAStatements.S_arxiv_2110_14008
import Mathlib

namespace OMA.S_arxiv_2110_14008

private lemma main_proof : ∀ (V : Type) [Fintype V] (joint : stdSimplex ℝ (V × Bool))
    (π : stdSimplex ℝ V),
    let q := ∑ ξ, joint.val (ξ, true)
    (∀ ξ, joint.val (ξ, true) = q * π.val ξ) →
    (∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0) ≤
      ∑ ξ, joint.val (ξ, false) := by
  intro V _ joint π q hq
  have hsum_joint : q + ∑ ξ : V, joint.val (ξ, false) = 1 := by
    have h1 : ∑ p : V × Bool, joint.val p = 1 := joint.2.2
    rw [Fintype.sum_prod_type] at h1
    simp only [Fintype.sum_bool] at h1
    rw [Finset.sum_add_distrib] at h1
    exact h1
  have hsum_pi : ∑ ξ : V, π.val ξ = 1 := π.2.2
  have h1mq : 1 - q = ∑ ξ : V, joint.val (ξ, false) := by linarith
  have h1mq_nn : 0 ≤ 1 - q := by
    rw [h1mq]
    exact Finset.sum_nonneg fun ξ _ => joint.2.1 (ξ, false)
  have hpt : ∀ ξ : V,
      max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0 ≤ (1 - q) * π.val ξ := by
    intro ξ
    have hpi_nn : 0 ≤ π.val ξ := π.2.1 ξ
    have hjf_nn : 0 ≤ joint.val (ξ, false) := joint.2.1 (ξ, false)
    rw [max_le_iff]
    constructor
    · rw [hq ξ]
      linarith
    · exact mul_nonneg h1mq_nn hpi_nn
  calc ∑ ξ : V, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0
      ≤ ∑ ξ : V, (1 - q) * π.val ξ := Finset.sum_le_sum fun ξ _ => hpt ξ
    _ = (1 - q) * ∑ ξ : V, π.val ξ := (Finset.mul_sum _ _ _).symm
    _ = ∑ ξ : V, joint.val (ξ, false) := by rw [hsum_pi, mul_one, h1mq]

end OMA.S_arxiv_2110_14008

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := OMA.S_arxiv_2110_14008.main_proof
