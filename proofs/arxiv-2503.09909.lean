import OMAStatements.S_arxiv_2503_09909
import Mathlib

theorem OMA.W299.det_step {K : Subfield ℝ} (a : K) :
    (OMA.S_arxiv_2503_09909.step a).det = -1 := by
  simp [OMA.S_arxiv_2503_09909.step, Matrix.det_fin_two]

theorem OMA.W299.det_unstep {K : Subfield ℝ} (a : K) :
    (OMA.S_arxiv_2503_09909.unstep a).det = -1 := by
  simp [OMA.S_arxiv_2503_09909.unstep, Matrix.det_fin_two]

theorem OMA.W299.det_continuant {K : Subfield ℝ} (l : List K) :
    (OMA.S_arxiv_2503_09909.continuant l).det = (-1) ^ l.length := by
  induction l with
  | nil => simp [OMA.S_arxiv_2503_09909.continuant]
  | cons a l ih =>
    unfold OMA.S_arxiv_2503_09909.continuant at ih ⊢
    rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, OMA.W299.det_step, List.length_cons,
      pow_succ]
    ring

theorem OMA.W299.norm_of_fixed {K : Subfield ℝ} (x : ℝ) (hx2 : x ^ 2 ∈ K) (hx : x ∉ K)
    (M : Matrix (Fin 2) (Fin 2) K) (h : OMA.S_arxiv_2503_09909.FixedBy M x) :
    (M 0 0 : ℝ) ^ 2 - x ^ 2 * (M 1 0 : ℝ) ^ 2 = ((M.det : K) : ℝ) := by
  unfold OMA.S_arxiv_2503_09909.FixedBy at h
  set y : K := ⟨x ^ 2, hx2⟩ with hy
  have hyx : (y : ℝ) = x ^ 2 := rfl
  have h1 : ((M 1 1 - M 0 0 : K) : ℝ) * x = ((M 0 1 - M 1 0 * y : K) : ℝ) := by
    push_cast
    rw [hyx]
    linear_combination -h
  have h2 : M 1 1 - M 0 0 = 0 := by
    by_contra hne
    apply hx
    have hne' : ((M 1 1 - M 0 0 : K) : ℝ) ≠ 0 := by exact_mod_cast hne
    have : x = (((M 0 1 - M 1 0 * y) / (M 1 1 - M 0 0) : K) : ℝ) := by
      push_cast
      push_cast at hne'
      field_simp
      push_cast at h1
      linarith
    rw [this]
    exact Subtype.mem _
  have h3 : M 1 1 = M 0 0 := sub_eq_zero.mp h2
  have h4 : (M 0 1 : ℝ) = (M 1 0 : ℝ) * x ^ 2 := by
    rw [h2] at h1
    push_cast at h1
    rw [hyx] at h1
    linarith
  rw [Matrix.det_fin_two]
  push_cast
  rw [h3, h4]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_09909.main := by
  intro K x hx2 hx period _
  refine ⟨fun hf => ?_, fun a₀ => ?_⟩
  · rw [OMA.W299.norm_of_fixed x hx2 hx _ hf, OMA.W299.det_continuant]
    push_cast
    rfl
  · intro M hf
    have e := OMA.W299.norm_of_fixed x hx2 hx _ hf
    have hd : ((M * OMA.S_arxiv_2503_09909.unstep a₀).det : K) = (-1) ^ period.length := by
      simp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, OMA.W299.det_step, OMA.W299.det_unstep,
        OMA.W299.det_continuant]
      ring
    rw [hd] at e
    have e0 : (M * OMA.S_arxiv_2503_09909.unstep a₀) 0 0 = M 0 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.S_arxiv_2503_09909.unstep]
    have e1 : (M * OMA.S_arxiv_2503_09909.unstep a₀) 1 0 = M 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.S_arxiv_2503_09909.unstep]
    rw [e0, e1] at e
    rw [e]
    push_cast
    rfl
