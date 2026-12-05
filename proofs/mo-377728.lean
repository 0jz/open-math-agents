import OMAStatements.S_mo_377728
import Mathlib

open OMA.S_mo_377728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377728.main) := by
  intro h
  obtain ⟨L, hL⟩ : ∃ L : E2 →L[ℝ] E3, ∀ u : E2,
      L u = u 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        u 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
    ⟨(EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
      by intro u; simp⟩
  have hinner : ∀ u v : E2, inner ℝ (L u) (L v) = inner ℝ u v := by
    intro u v
    rw [hL, hL]
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      PiLp.inner_apply, Fin.sum_univ_two]
  have hN : ∀ u : E2, inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (L u) = 0 := by
    intro u
    rw [hL]
    simp [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
  have hsec : ∀ p u v,
      second (⇑L) (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) p u v = 0 := by
    intro p u v
    simp [second]
  have hinj : Function.Injective (⇑L) := by
    intro u v huv
    have h1 : inner ℝ (L (u - v)) (L (u - v)) = inner ℝ (u - v) (u - v) := hinner _ _
    rw [map_sub, huv, sub_self, inner_zero_left] at h1
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h1.symm)
  obtain ⟨r, hr, hq⟩ := h (⇑L) (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    L.contDiff contDiff_const hinj
    (by intro p u v; rw [ContinuousLinearMap.fderiv]; exact hinner u v)
    (by intro p; simp)
    (by intro p u; rw [ContinuousLinearMap.fderiv]; exact hN u)
    (by intro p; simp [hsec])
    0 (fun u v => hsec 0 u v)
  have hq' := hq ((r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    simp
    linarith) (fun u v => hsec _ u v)
  rw [smul_eq_zero] at hq'
  rcases hq' with h0 | h0
  · linarith
  · rw [EuclideanSpace.single_eq_zero_iff] at h0
    exact one_ne_zero h0
