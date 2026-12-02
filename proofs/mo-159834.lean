import OMAStatements.S_mo_159834
import Mathlib

namespace OMA.W210_159834

noncomputable def f (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (1 + ((n : ℝ) + 1) * x))

lemma f_nonneg_arg (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : f n x = 1 := by
  unfold f
  have : 0 ≤ ((n : ℝ) + 1) * x := mul_nonneg (by positivity) hx
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma f_neg (n : ℕ) (x : ℝ) (hx : ((n : ℝ) + 1) * x ≤ -1) : f n x = 0 := by
  unfold f
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

end OMA.W210_159834

open OMA.W210_159834 in
theorem OMA.solution : type_of% @OMA.S_mo_159834.main := by
  intro h
  have hE := h f
    (fun n => by unfold f; fun_prop)
    (fun n x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
    (by
      intro x
      by_cases hx : 0 ≤ x
      · simp only [OMA.S_mo_159834.I, if_pos hx]
        simp only [f_nonneg_arg _ _ hx]
        exact tendsto_const_nhds
      · simp only [OMA.S_mo_159834.I, if_neg hx]
        rw [not_le] at hx
        obtain ⟨N, hN⟩ := exists_nat_gt (-1 / x)
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        symm
        apply f_neg
        have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
        have h2 : -1 / x < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff_of_neg hx] at h2
        linarith)
    (by
      intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with x hx
      symm
      apply f_neg
      have : (0:ℝ) ≤ n := by positivity
      nlinarith)
    (by
      intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      exact (f_nonneg_arg n x hx).symm)
  obtain ⟨h1, -⟩ := hE 0
  have hu : Filter.Tendsto (fun n : ℕ => -1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    rw [neg_zero] at this
    refine this.congr (fun n => ?_)
    rw [neg_div]
  have h2 := h1 _ hu
  have hval : ∀ n : ℕ, f n (-1 / ((n : ℝ) + 1)) = 0 := by
    intro n
    apply f_neg
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_comm, div_mul_cancel₀ _ this]
  simp only [hval, OMA.S_mo_159834.I, le_refl, if_pos, EReal.coe_zero, Filter.liminf_const] at h2
  norm_num at h2
  exact absurd h2 (by norm_num)

