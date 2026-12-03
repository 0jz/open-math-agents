import OMAStatements.S_arxiv_1911_12041
import Mathlib
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hp hg ht hf
  obtain ⟨z,hz⟩ := hf
  let q := fun x : H => T (A x) - A x
  have est (x w : H) (hw : T (A w) = A w) : ⟪A.adjoint (q x), x-w⟫_ℝ + ‖q x‖^2 ≤ 0 := by
    rw [A.adjoint_inner_left, map_sub]
    have h := ht.2 (A x) (A w) hw
    change ⟪q x, T (A x) - A w⟫_ℝ ≤ 0 at h
    rw [show T (A x) - A w = q x + (A x - A w) by dsimp [q]; abel, inner_add_right, real_inner_self_eq_norm_sq] at h
    linarith
  have form (x : H) : x - γ • A.adjoint (A x - T (A x)) = x + γ • A.adjoint (q x) := by
    rw [show A x - T (A x) = -q x by simp [q], map_neg, smul_neg, sub_neg_eq_add]
  refine ⟨⟨z, by simp [hz]⟩, ?_⟩
  intro x w hw
  change w - _ = w at hw
  rw [form, add_eq_left] at hw
  have hw0 : A.adjoint (q w) = 0 := (smul_eq_zero.mp hw).resolve_left hp.ne'
  have he := est w z hz
  rw [hw0, inner_zero_left] at he
  have hqw : q w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (q w)])
  have h := est x w (sub_eq_zero.mp hqw)
  have hb := A.adjoint.le_opNorm (q x)
  rw [ContinuousLinearMap.adjoint.norm_map] at hb
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow] at hb2
  have ha : 0 < ‖A‖^2 := lt_of_le_of_ne (sq_nonneg _) (by intro e; rw [← e] at hg; simp at hg; linarith)
  have hc := (lt_div_iff₀ ha).mp hg
  dsimp
  rw [form x]
  rw [show x + γ • A.adjoint (q x) - x = γ • A.adjoint (q x) by abel, show x + γ • A.adjoint (q x) - w = (x-w) + γ • A.adjoint (q x) by abel]
  rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  apply mul_nonpos_of_nonneg_of_nonpos hp.le
  nlinarith [mul_le_mul_of_nonneg_left hb2 hp.le, mul_le_mul_of_nonneg_right hc.le (sq_nonneg ‖q x‖)]
