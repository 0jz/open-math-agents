import OMAStatements.S_mo_322819
import Mathlib

namespace W267_322819

open OMA.S_mo_322819

lemma telescope (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ j ∈ Finset.range (n + 1), a j * z ^ (j + 1) =
      a n * z ^ (n + 2) - a 0 * z - ∑ j ∈ Finset.range n, (a (j + 1) - a j) * z ^ (j + 2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    ring

lemma norm_phase (α : ℝ) : ‖phase α‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma two_le_sin (β : ℝ) (h : |β| ≤ 1 / 2) : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
  have hpi := Real.pi_pos
  rcases le_or_gt 0 β with hb | hb
  · have := Real.mul_le_sin (x := Real.pi * β) (by positivity)
      (by rw [abs_of_nonneg hb] at h; nlinarith)
    rw [abs_of_nonneg hb]
    have e : 2 / Real.pi * (Real.pi * β) = 2 * β := by field_simp
    rw [e] at this
    exact this.trans (le_abs_self _)
  · have := Real.mul_le_sin (x := Real.pi * (-β)) (by nlinarith)
      (by rw [abs_of_neg hb] at h; nlinarith)
    rw [abs_of_neg hb]
    have e : 2 / Real.pi * (Real.pi * (-β)) = 2 * (-β) := by field_simp
    rw [e, show Real.pi * -β = -(Real.pi * β) by ring, Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

lemma phase_lb (α : ℝ) : 4 * distanceToInt α ≤ ‖phase α - 1‖ := by
  unfold phase distanceToInt
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  set k : ℤ := ⌊α + 1 / 2⌋ with hk
  have h1 : (k : ℝ) ≤ α + 1 / 2 := Int.floor_le _
  have h2 : α + 1 / 2 < k + 1 := Int.lt_floor_add_one _
  have hβ : |α - k| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have e : 2 * Real.pi * α / 2 = Real.pi * (α - k) + k * Real.pi := by ring
  rw [e, Real.sin_add_int_mul_pi, abs_mul]
  have : |((-1 : ℝ) ^ k)| = 1 := by simp
  rw [this, one_mul]
  have := two_le_sin (α - k) hβ
  linarith

end W267_322819

open W267_322819 OMA.S_mo_322819 Set in
theorem OMA.solution : type_of% @OMA.S_mo_322819.main := by
  intro w hw _
  have hc : Continuous w := hw.continuous
  have hd : Continuous (deriv w) := hw.continuous_deriv (by simp)
  have hdiff : Differentiable ℝ w := hw.differentiable (by simp)
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuousOn
  have h0mem : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 h0mem)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 h0mem)
  have hlip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖w y - w x‖ ≤ L * |y - x| := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hdiff z) hL
      (convex_Icc 0 1) hx hy
    simpa [Real.norm_eq_abs] using this
  refine ⟨2 * W + L + 1, by positivity, ?_⟩
  intro α X hX
  set N := ⌊X⌋₊ with hN
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX.le
  set a : ℕ → ℂ := fun j => w (((j : ℝ) + 1) / X) with ha
  have hmem : ∀ j, j < N → ((j : ℝ) + 1) / X ∈ Icc (0:ℝ) 1 := by
    intro j hj
    have : ((j : ℝ) + 1) ≤ N := by exact_mod_cast hj
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hX]; linarith
  have haW : ∀ j, j < N → ‖a j‖ ≤ W := fun j hj => hW _ (hmem j hj)
  set z := phase α with hz
  have hz1 : ‖z‖ = 1 := norm_phase α
  set S := ∑ j ∈ Finset.range N, a j * z ^ (j + 1) with hS
  show ‖S‖ ≤ _
  have b1 : ‖S‖ ≤ X * W := by
    calc ‖S‖ ≤ ∑ j ∈ Finset.range N, ‖a j * z ^ (j + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, W := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul, norm_pow, hz1, one_pow, mul_one]
          exact haW j (Finset.mem_range.1 hj)
      _ = N * W := by simp
      _ ≤ X * W := by gcongr
  have b2 : ‖z - 1‖ * ‖S‖ ≤ 2 * W + L := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [hS, h0]; simp; positivity
    · obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [← norm_mul, hS, hn, telescope]
      have hnX : (n : ℝ) ≤ X := by
        have : (n : ℝ) + 1 = N := by rw [hn]; push_cast; ring
        linarith
      have hdiffb : ∀ j ∈ Finset.range n, ‖(a (j + 1) - a j) * z ^ (j + 2)‖ ≤ L / X := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        rw [norm_mul, norm_pow, hz1, one_pow, mul_one]
        have := hlip _ (hmem j (by omega)) _ (hmem (j + 1) (by omega))
        simp only [ha]
        convert this using 1
        have e : (((j + 1 : ℕ) : ℝ) + 1) / X - ((j : ℝ) + 1) / X = X⁻¹ := by
          push_cast; ring
        rw [e, abs_of_pos (inv_pos.2 hX), div_eq_mul_inv]
      have hsum : ‖∑ j ∈ Finset.range n, (a (j + 1) - a j) * z ^ (j + 2)‖ ≤ L := by
        calc _ ≤ ∑ j ∈ Finset.range n, ‖(a (j + 1) - a j) * z ^ (j + 2)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range n, L / X := Finset.sum_le_sum hdiffb
          _ = n * (L / X) := by simp
          _ ≤ L := by
            rw [mul_div_assoc', div_le_iff₀ hX]
            nlinarith
      have hA : ‖a n * z ^ (n + 2)‖ ≤ W := by
        rw [norm_mul, norm_pow, hz1, one_pow, mul_one]; exact haW n (by omega)
      have hB : ‖a 0 * z‖ ≤ W := by
        rw [norm_mul, hz1, mul_one]; exact haW 0 (by omega)
      calc _ ≤ ‖a n * z ^ (n + 2) - a 0 * z‖ +
            ‖∑ j ∈ Finset.range n, (a (j + 1) - a j) * z ^ (j + 2)‖ := norm_sub_le _ _
        _ ≤ ‖a n * z ^ (n + 2)‖ + ‖a 0 * z‖ + L := by
            gcongr; exact norm_sub_le _ _
        _ ≤ 2 * W + L := by linarith
  have hlb := phase_lb α
  rw [← hz] at hlb
  have hd0 : 0 ≤ distanceToInt α := abs_nonneg _
  have hS0 : 0 ≤ ‖S‖ := norm_nonneg _
  split_ifs with h
  · nlinarith
  · have hdpos : 0 < distanceToInt α := lt_of_le_of_ne hd0 (Ne.symm h)
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (by nlinarith) ?_
    rw [le_mul_inv_iff₀ hdpos]
    nlinarith [mul_le_mul_of_nonneg_right hlb hS0]
