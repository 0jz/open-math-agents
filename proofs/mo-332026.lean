import OMAStatements.S_mo_332026

open OMA.S_mo_332026
open Set

namespace OMA

lemma mo332026_dist (x y : E) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma mo332026_map : ∃ F : E →ₗ[ℝ] E,
    (∀ x, (F x).ofLp 0 = (5 / 16 : ℝ) * x.ofLp 0) ∧
    (∀ x, (F x).ofLp 1 = x.ofLp 1) := by
  let F : E →ₗ[ℝ] E :=
    { toFun := fun x => !₂[(5 / 16 : ℝ) * x.ofLp 0, x.ofLp 1]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := by
        intro r x
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  exact ⟨F, fun x => rfl, fun x => rfl⟩

lemma mo332026_seg (F : E →ₗ[ℝ] E) (x y : E) :
    F '' segment ℝ x y = segment ℝ (F x) (F y) := by
  ext z
  constructor
  · rintro ⟨w, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, hab, by simp⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a • x + b • y, ⟨a, b, ha, hb, hab, rfl⟩, by simp⟩

lemma mo332026_lengths : l = ![20, 20, 32] ∧ l' = ![13, 13, 10] := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [l, l'] <;>
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp <;>
    rw [mo332026_dist] <;> norm_num [A, B, C, A', B', C']

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_332026.main := by
  constructor
  · obtain ⟨F, h0, h1⟩ := OMA.mo332026_map
    have hL : LipschitzWith 1 F := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [NNReal.coe_one, one_mul]
      apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      rw [OMA.mo332026_dist, OMA.mo332026_dist, h0, h0, h1, h1]
      nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0)]
    have hA : F A = A' := by
      ext i
      fin_cases i <;> norm_num [h0, h1, A, A']
    have hB : F B = B' := by
      ext i
      fin_cases i <;> norm_num [h0, h1, B, B']
    have hC : F C = C' := by
      ext i
      fin_cases i <;> norm_num [h0, h1, C, C']
    refine ⟨F, hL, hA, hB, hC, ?_, ?_, ?_⟩ <;>
      simp only [OMA.mo332026_seg, hA, hB, hC]
  · intro σ
    obtain ⟨hl, hl'⟩ := OMA.mo332026_lengths
    have hs (a b : Fin 3) (hab : a ≠ b) : (23 : ℝ) ≤ l' a + l' b := by
      fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
    have ht (c : Fin 3) : l' c ≤ (13 : ℝ) := by
      fin_cases c <;> norm_num [hl']
    refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
    have hd : σ 0 ≠ σ 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (σ.injective e)
    have hh : l 0 + l 1 - l 2 = (8 : ℝ) := by
      rw [hl]
      change (20 : ℝ) + 20 - 32 = 8
      norm_num
    rw [hh]
    linarith [hs _ _ hd, ht (σ 2)]