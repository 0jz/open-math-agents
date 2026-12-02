import OMAStatements.S_arxiv_2605_29186

/-!
# Disproof of `arxiv-2605.29186` (Uniqueness for regularized ADSC discretization)

Disproves the fixed-mesh uniqueness question by exhibiting an explicit integer counterexample
on the `3 × 3` mesh (`m = 3`, interior `2 × 2` grid) with parameters
`diffusion = 1`, `betaX = 12`, `betaY = 0`, `delta = 1`, `gammaMin = 1`, `gammaMax = 1`,
`kappa = 4`, and shifted piecewise-linear ramp `s(t) = max 0 (min 1 (1000 * (t - 998 / 1000)))`.
The distinct interior grids `u0 = [[44, 44], [3, 3]]` (with `activation = 0` everywhere) and
`v0 = [[25, 25], [0, 0]]` (with `activation = 1` on the first column and `0` on the second)
both map to the identical right-hand side `[[4275, 4275], [-2475, -2475]]`.
-/

namespace OMA.D_arxiv_2605_29186

open OMA.S_arxiv_2605_29186

private def p0 : Parameters :=
  { diffusion := 1
    betaX := 12
    betaY := 0
    delta := 1
    gammaMin := 1
    gammaMax := 1
    kappa := 4 }

private noncomputable def s0 (t : ℝ) : ℝ :=
  max 0 (min 1 (1000 * (t - 998 / 1000)))

private def u0 : Grid 3 := fun i _ => if i = 0 then 44 else 3
private def v0 : Grid 3 := fun i _ => if i = 0 then 25 else 0

private lemma clamp_lip (a b : ℝ) :
    |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |a - b| := by
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma s0_mono : MonotoneOn s0 (Set.Ici 0) := by
  intro x _ y _ hxy
  unfold s0
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

private lemma s0_lip : ∃ L : NNReal, LipschitzOnWith L s0 (Set.Ici 0) := by
  refine ⟨1000, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x _ y _
  rw [Real.dist_eq, Real.dist_eq]
  have h1 := clamp_lip (1000 * (x - 998 / 1000)) (1000 * (y - 998 / 1000))
  have h2 : |1000 * (x - 998 / 1000) - 1000 * (y - 998 / 1000)| = 1000 * |x - y| := by
    rw [show (1000 : ℝ) * (x - 998 / 1000) - 1000 * (y - 998 / 1000) = 1000 * (x - y) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
  simpa [s0, h2] using h1

private lemma s0_zero : s0 0 = 0 := by
  unfold s0; norm_num

private lemma s0_mem (t : ℝ) (_ : t ≥ 0) : s0 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold s0
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma value_of_in (u : Grid 3) (i j : ℤ) (hi0 : 0 ≤ i) (hi1 : i < 2)
    (hj0 : 0 ≤ j) (hj1 : j < 2) :
    value u i j = u ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩ := by
  unfold value
  rw [dif_pos ⟨hi0, hi1⟩, dif_pos ⟨hj0, hj1⟩]

private lemma value_of_out (u : Grid 3) (i j : ℤ)
    (hout : ¬ (0 ≤ i ∧ i < 2 ∧ 0 ≤ j ∧ j < 2)) :
    value u i j = 0 := by
  unfold value
  split_ifs <;> first | rfl | omega

private lemma value_out_left (u : Grid 3) (j : ℤ) : value u (-1) j = 0 :=
  value_of_out u (-1) j (by omega)
private lemma value_out_right (u : Grid 3) (j : ℤ) : value u 2 j = 0 :=
  value_of_out u 2 j (by omega)
private lemma value_out_bot (u : Grid 3) (i : ℤ) : value u i (-1) = 0 :=
  value_of_out u i (-1) (by omega)
private lemma value_out_top (u : Grid 3) (i : ℤ) : value u i 2 = 0 :=
  value_of_out u i 2 (by omega)

private lemma vu_00 : value u0 0 0 = 44 := by rw [value_of_in _ 0 0 (by omega) (by omega) (by omega) (by omega)]; rfl
private lemma vu_01 : value u0 0 1 = 44 := by rw [value_of_in _ 0 1 (by omega) (by omega) (by omega) (by omega)]; rfl
private lemma vu_10 : value u0 1 0 = 3 := by rw [value_of_in _ 1 0 (by omega) (by omega) (by omega) (by omega)]; rfl
private lemma vu_11 : value u0 1 1 = 3 := by rw [value_of_in _ 1 1 (by omega) (by omega) (by omega) (by omega)]; rfl

private lemma vv_00 : value v0 0 0 = 25 := by rw [value_of_in _ 0 0 (by omega) (by omega) (by omega) (by omega)]; rfl
private lemma vv_01 : value v0 0 1 = 25 := by rw [value_of_in _ 0 1 (by omega) (by omega) (by omega) (by omega)]; rfl
private lemma vv_10 : value v0 1 0 = 0 := by rw [value_of_in _ 1 0 (by omega) (by omega) (by omega) (by omega)]; rfl
private lemma vv_11 : value v0 1 1 = 0 := by rw [value_of_in _ 1 1 (by omega) (by omega) (by omega) (by omega)]; rfl

private lemma score_u0_0 (j : ℤ) (hj : j = 0 ∨ j = 1) :
    score p0 u0 0 j = 4675968 / 4687633 := by
  rcases hj with rfl | rfl <;>
    (unfold score p0
     simp [vu_00, vu_01, vu_10, vu_11, value_out_left, value_out_bot, value_out_top]
     norm_num)

private lemma score_u0_1 (j : ℤ) (hj : j = 0 ∨ j = 1) :
    score p0 u0 1 j = 0 := by
  rcases hj with rfl | rfl <;>
    (unfold score p0
     simp [vu_00, vu_01, vu_10, vu_11, value_out_right, value_out_bot, value_out_top]
     norm_num)

private lemma score_v0_0 (j : ℤ) (hj : j = 0 ∨ j = 1) :
    score p0 v0 0 j = 1620000 / 1620001 := by
  rcases hj with rfl | rfl <;>
    (unfold score p0
     simp [vv_00, vv_01, vv_10, vv_11, value_out_left, value_out_bot, value_out_top]
     norm_num)

private lemma score_v0_1 (j : ℤ) (hj : j = 0 ∨ j = 1) :
    score p0 v0 1 j = 0 := by
  rcases hj with rfl | rfl <;>
    (unfold score p0
     simp [vv_00, vv_01, vv_10, vv_11, value_out_right, value_out_bot, value_out_top])

private lemma chi_u0 (i j : ℤ) : activation p0 s0 u0 i j = 0 := by
  unfold activation
  split_ifs with h
  · have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl
    · rw [score_u0_0 j hj]; unfold s0; norm_num
    · rw [score_u0_1 j hj]; unfold s0; norm_num
  · rfl

private lemma chi_v0_00 : activation p0 s0 v0 0 0 = 1 := by
  unfold activation
  rw [if_pos (by omega), score_v0_0 0 (Or.inl rfl)]
  unfold s0; norm_num

private lemma chi_v0_01 : activation p0 s0 v0 0 1 = 1 := by
  unfold activation
  rw [if_pos (by omega), score_v0_0 1 (Or.inr rfl)]
  unfold s0; norm_num

private lemma chi_v0_other (i j : ℤ) (h : ¬ (i = 0 ∧ (j = 0 ∨ j = 1))) :
    activation p0 s0 v0 i j = 0 := by
  unfold activation
  split_ifs with hin
  · have hi : i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    subst hi
    rw [score_v0_1 j hj]; unfold s0; norm_num
  · rfl

private lemma chi_v0_row1 (j : ℤ) : activation p0 s0 v0 1 j = 0 := chi_v0_other 1 j (by omega)
private lemma chi_v0_left (j : ℤ) : activation p0 s0 v0 (-1) j = 0 := chi_v0_other (-1) j (by omega)
private lemma chi_v0_right (j : ℤ) : activation p0 s0 v0 2 j = 0 := chi_v0_other 2 j (by omega)
private lemma chi_v0_bot (i : ℤ) : activation p0 s0 v0 i (-1) = 0 := chi_v0_other i (-1) (by omega)
private lemma chi_v0_top (i : ℤ) : activation p0 s0 v0 i 2 = 0 := chi_v0_other i 2 (by omega)

private lemma peclet_p0 : peclet p0 (1 / (3 : ℕ)) = 2 := by
  unfold peclet p0
  have hsq : Real.sqrt ((12 : ℝ) ^ 2 + 0 ^ 2) = 12 := by
    rw [show (12 : ℝ) ^ 2 + 0 ^ 2 = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

private lemma baseline_p0 : baseline p0 2 = 1 := by
  unfold baseline p0
  norm_num

private lemma applied_u0_eq (a b : Fin 2) :
    applied p0 s0 u0 a b = if a = 0 then 4275 else -2475 := by
  fin_cases a <;> fin_cases b <;>
    (unfold applied
     dsimp only
     rw [peclet_p0, baseline_p0]
     simp [chi_u0, vu_00, vu_01, vu_10, vu_11,
       value_out_left, value_out_right, value_out_bot, value_out_top]
     dsimp only [p0]
     norm_num)

private lemma applied_v0_eq (a b : Fin 2) :
    applied p0 s0 v0 a b = if a = 0 then 4275 else -2475 := by
  fin_cases a <;> fin_cases b <;>
    (unfold applied
     dsimp only
     rw [peclet_p0, baseline_p0]
     simp [chi_v0_00, chi_v0_01, chi_v0_row1, chi_v0_left, chi_v0_right, chi_v0_bot, chi_v0_top,
       vv_00, vv_01, vv_10, vv_11,
       value_out_left, value_out_right, value_out_bot, value_out_top]
     dsimp only [p0]
     norm_num)

private theorem disproof_main : ¬ (type_of% @OMA.S_arxiv_2605_29186.main) := by
  intro hmain
  have heq : applied p0 s0 u0 = applied p0 s0 v0 := by
    funext a b
    rw [applied_u0_eq, applied_v0_eq]
  have huv : u0 = v0 :=
    hmain 3 (by decide) p0 (by norm_num [p0]) (by norm_num [p0]) (by norm_num [p0])
      (by norm_num [p0]) (by norm_num [p0]) s0 s0_mono s0_lip s0_zero s0_mem
      (applied p0 s0 u0) u0 v0 rfl heq.symm
  have h00 : u0 0 0 = v0 0 0 := congrFun (congrFun huv 0) 0
  norm_num [u0, v0] at h00

end OMA.D_arxiv_2605_29186

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_29186.main) :=
  OMA.D_arxiv_2605_29186.disproof_main
