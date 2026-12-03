import OMAStatements.S_mo_286399
import Mathlib

open Matrix Filter Topology
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
private abbrev so := specialOrthogonalGroup (Fin 3) ℝ
private noncomputable def rz (t : ℝ) : M := !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]
private noncomputable def ry (t : ℝ) : M := !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]
private noncomputable def eu (x : ℝ × ℝ × ℝ) := rz x.1 * ry x.2.1 * rz x.2.2
private lemma rz_mem (t : ℝ) : rz t ∈ so := by
  unfold so specialOrthogonalGroup
  dsimp [specialUnitaryGroup, unitary]
  constructor
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.transpose_apply] <;> nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rz, Matrix.det_fin_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]
private lemma ry_mem (t : ℝ) : ry t ∈ so := by
  unfold so specialOrthogonalGroup
  dsimp [specialUnitaryGroup, unitary]
  constructor
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [ry, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.transpose_apply] <;> nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [ry, Matrix.det_fin_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]
private lemma eu_mem (x) : eu x ∈ so := so.mul_mem (so.mul_mem (rz_mem _) (ry_mem _)) (rz_mem _)
private noncomputable def obj (R : M) := max 0 (1 + R 0 2 ^ 2 - R 1 2 ^ 2)
private lemma obj_eu (x) : obj (eu x) = max 0 (1 + (Real.cos x.1 * Real.sin x.2.1)^2 - (Real.sin x.1 * Real.sin x.2.1)^2) := by
  simp [obj, eu, rz, ry, Matrix.mul_apply, Fin.sum_univ_three]
private noncomputable def path (t : ℝ) := eu (Real.pi / 2, t, -(Real.pi / 2))
private lemma path_zero : path 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [path, eu, rz, ry, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> first | left; rfl | right; rfl | change (1 : ℝ) * 1 = 1; norm_num
private lemma path_cont : Continuous path := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [path, eu, rz, ry, Matrix.mul_apply, Fin.sum_univ_three] <;> fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  change (∀ x, eu x ∈ so) ∧ ∃ f : M → ℝ, Continuous f ∧ (∀ R ∈ so, 0 ≤ f R) ∧ IsLocalMin (f ∘ eu) 0 ∧ ¬ IsLocalMinOn f (so : Set M) 1
  refine ⟨eu_mem, obj, ?_, fun _ _ => le_max_left _ _, ?_, ?_⟩
  · unfold obj
    fun_prop
  · change ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), obj (eu 0) ≤ obj (eu x)
    have hc : Continuous (fun x : ℝ × ℝ × ℝ => Real.cos x.1 ^ 2 - Real.sin x.1 ^ 2) := by fun_prop
    have hp := hc.continuousAt (x := 0) (lt_mem_nhds (show (0 : ℝ) < Real.cos (0 : ℝ)^2 - Real.sin (0 : ℝ)^2 by norm_num))
    filter_upwards [hp] with x hx
    rw [obj_eu, obj_eu]
    norm_num
    have hi : 0 ≤ (Real.cos x.1 * Real.sin x.2.1)^2 - (Real.sin x.1 * Real.sin x.2.1)^2 := by
      have he : (Real.cos x.1 * Real.sin x.2.1)^2 - (Real.sin x.1 * Real.sin x.2.1)^2 = (Real.cos x.1 ^ 2 - Real.sin x.1 ^ 2) * (Real.sin x.2.1)^2 := by ring
      rw [he]
      exact mul_nonneg (le_of_lt hx) (sq_nonneg _)
    linarith
  · intro h
    have ht : Tendsto path (𝓝[>] 0) (𝓝[(so : Set M)] 1) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · rw [← path_zero]
        exact path_cont.continuousAt.mono_left nhdsWithin_le_nhds
      · exact .of_forall (fun t => eu_mem _)
    have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, obj 1 ≤ obj (path t) := ht.eventually h
    have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi := nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht0, htpi, hle⟩ := (hp.and (hs.and hh)).exists
    have ha : obj 1 = 1 := by
      norm_num [obj, Matrix.one_apply, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
    rw [ha, path, obj_eu] at hle
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
    apply (not_lt_of_ge hle)
    apply max_lt
    · norm_num
    · simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_pos_of_pos hsin]
