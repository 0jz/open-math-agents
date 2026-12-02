import OMAStatements.S_mo_179414
import Mathlib

open OMA.S_mo_179414 Quaternion

private lemma coords (b c d : ℝ) (z : ℂ) : φ b c d z = ⟨z.re,z.im*b,z.im*c,z.im*d⟩ := by
  ext
  · change z.re + z.im * 0 = z.re
    ring
  all_goals change 0 + _ = _; rw [zero_add]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext
    · rw [re_mul]; change 0*0-b*b-c*c-d*d = -1; nlinarith
    · rw [imI_mul]; dsimp [q]; ring
    · rw [imJ_mul]; dsimp [q]; ring
    · rw [imK_mul]; dsimp [q]; ring
  · intro z w
    ext
    · rw [re_mul]; simp only [coords, Complex.mul_re]; linear_combination z.im*w.im*h
    · rw [imI_mul]; simp only [coords, Complex.mul_im]; ring
    · rw [imJ_mul]; simp only [coords, Complex.mul_im]; ring
    · rw [imK_mul]; simp only [coords, Complex.mul_im]; ring
  · simp [φ]
  · intro z hz
    have H := Complex.sq_norm z
    rw [hz] at H
    simp [Complex.normSq_apply] at H
    simp [Quaternion.normSq_def] 
    rw [coords]
    linear_combination z.im ^ 2 * h - H
