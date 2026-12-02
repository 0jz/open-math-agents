import OMAStatements.S_mo_474121
import Mathlib

open Set

namespace OMA.S_mo_474121

private lemma convexOn_abs_mul (c : ℝ) (i : Fin d) :
    ConvexOn ℝ univ (fun a : Fin d → ℝ => |a i * c|) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht _ => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |(s * x i + t * y i) * c|
      = |s * (x i * c) + t * (y i * c)| := by ring_nf
    _ ≤ |s * (x i * c)| + |t * (y i * c)| := abs_add_le _ _
    _ = s * |x i * c| + t * |y i * c| := by
        rw [abs_mul s, abs_mul t, abs_of_nonneg hs, abs_of_nonneg ht]

private lemma convexOn_levelOne_l1 (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ univ (fun a => ∑ i, |levelOne p a i|) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [levelOne, smul_eq_mul] using (convexOn_abs_mul (p i) i).2 (mem_univ x) (mem_univ y) hs ht hst

private lemma convexOn_levelOne_l2 (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ univ (fun a => Real.sqrt (oneNormSq (levelOne p a))) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun a => (EuclideanSpace.equiv (Fin d) ℝ).symm (levelOne p a)
      map_add' := fun x y => by
        ext i; simp [levelOne, add_mul]
      map_smul' := fun r x => by
        ext i; simp [levelOne, mul_assoc] }
  have hnorm : ∀ a : Fin d → ℝ, Real.sqrt (oneNormSq (levelOne p a)) = ‖L a‖ := by
    intro a
    rw [EuclideanSpace.norm_eq]
    congr 1
    unfold oneNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [L, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  refine ⟨convex_univ, fun x _ y _ s t hs ht _ => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  calc ‖s • L x + t • L y‖
      ≤ ‖s • L x‖ + ‖t • L y‖ := norm_add_le _ _
    _ = s * ‖L x‖ + t * ‖L y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]

private def rectPath : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

private lemma levelTwo_rectPath (a : Fin 2 → ℝ) :
    levelTwo rectPath a 0 0 = 0 ∧
    levelTwo rectPath a 1 1 = 0 ∧
    levelTwo rectPath a 0 1 = a 0 * a 1 ∧
    levelTwo rectPath a 1 0 = -(a 0 * a 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold levelTwo rectPath
     simp only [Fin.sum_univ_four, Finset.sum_filter, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val]
     norm_num [Fin.lt_def]
     try ring)

private theorem w_main :
    (∀ (d : ℕ) (p : Fin d → ℝ),
      ConvexOn ℝ univ (fun a => ∑ i, |levelOne p a i|) ∧
      ConvexOn ℝ univ (fun a => Real.sqrt (oneNormSq (levelOne p a)))) ∧
    (∃ p : Fin 4 → Fin 2 → ℝ,
      ¬ ConvexOn ℝ univ (fun a => ∑ i, ∑ j, |levelTwo p a i j|) ∧
      ¬ ConvexOn ℝ univ (fun a => Real.sqrt (twoNormSq (levelTwo p a)))) := by
  refine ⟨fun d p => ⟨convexOn_levelOne_l1 d p, convexOn_levelOne_l2 d p⟩, rectPath, ?_, ?_⟩
  · intro hconv
    have h := hconv.2 (mem_univ ![1, 0]) (mem_univ ![0, 1]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Fin.sum_univ_two, smul_eq_mul] at h
    have h1 := levelTwo_rectPath ![1, 0]
    have h2 := levelTwo_rectPath ![0, 1]
    have h3 := levelTwo_rectPath ((1 / 2 : ℝ) • ![1, 0] + (1 / 2 : ℝ) • ![0, 1])
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
      h3.1, h3.2.1, h3.2.2.1, h3.2.2.2] at h
    norm_num at h
  · intro hconv
    have h := hconv.2 (mem_univ ![1, 0]) (mem_univ ![0, 1]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [twoNormSq, Fin.sum_univ_two, smul_eq_mul] at h
    have h1 := levelTwo_rectPath ![1, 0]
    have h2 := levelTwo_rectPath ![0, 1]
    have h3 := levelTwo_rectPath ((1 / 2 : ℝ) • ![1, 0] + (1 / 2 : ℝ) • ![0, 1])
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
      h3.1, h3.2.1, h3.2.2.1, h3.2.2.2] at h
    norm_num at h
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)]

end OMA.S_mo_474121

theorem OMA.solution : type_of% @OMA.S_mo_474121.main := OMA.S_mo_474121.w_main
