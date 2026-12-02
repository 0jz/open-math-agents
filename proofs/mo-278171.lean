import OMAStatements.S_mo_278171
import Mathlib

namespace OMA.W223f
open OMA.S_mo_278171 Set

theorem hcw_iff {n : ℕ} (p : Fin n → ℝ × ℝ) (s : Set (Fin n)) (q : ℝ × ℝ) :
    HasConvexWeights p s q ↔ q ∈ convexHull ℝ (p '' s) := by
  classical
  constructor
  · rintro ⟨w, hw0, hws, hw1, rfl⟩
    have e1 : ∑ i, w i = ∑ i ∈ Finset.univ.filter (fun i => i ∈ s), w i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · rw [if_pos hi]
      · rw [if_neg hi, hws i hi]
    have e2 : ∑ i, w i • p i = ∑ i ∈ Finset.univ.filter (fun i => i ∈ s), w i • p i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · rw [if_pos hi]
      · rw [if_neg hi, hws i hi, zero_smul]
    rw [e2]
    apply (convex_convexHull ℝ (p '' s)).sum_mem
    · intro i _; exact hw0 i
    · rw [← e1]; exact hw1
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact subset_convexHull ℝ _ (mem_image_of_mem p hi.2)
  · intro hq
    have hconv : Convex ℝ {q | HasConvexWeights p s q} := by
      rintro x ⟨w, hw0, hws, hw1, rfl⟩ y ⟨v, hv0, hvs, hv1, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * w i + b * v i, ?_, ?_, ?_, ?_⟩
      · intro i; have := hw0 i; have := hv0 i; positivity
      · intro i hi; show a * w i + b * v i = 0; rw [hws i hi, hvs i hi]; ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hv1]
        linarith
      · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [add_smul, mul_smul, mul_smul]
    have hsub : p '' s ⊆ {q | HasConvexWeights p s q} := by
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro j; show (0:ℝ) ≤ if j = i then 1 else 0; split_ifs <;> norm_num
      · intro j hj
        show (if j = i then (1:ℝ) else 0) = 0
        rw [if_neg]
        rintro rfl; exact hj hi
      · simp
      · simp
    exact convexHull_min hsub hconv hq

theorem comb (C : Set (ℝ × ℝ)) (hC : Convex ℝ C) (a b c d : ℝ) (h1 : (a, c) ∈ C)
    (h2 : (b, d) ∈ C) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b, (1 - t) * c + t * d) ∈ C := by
  have := hC h1 h2 (sub_nonneg.2 ht1) ht0 (by ring)
  simpa using this

theorem square (C : Set (ℝ × ℝ)) (hC : Convex ℝ C) (ε : ℝ) (hε : 0 < ε)
    (h1 : (-ε, -ε) ∈ C) (h2 : (-ε, ε) ∈ C) (h3 : (ε, -ε) ∈ C) (h4 : (ε, ε) ∈ C)
    (x y : ℝ) (hx : |x| < ε) (hy : |y| < ε) : (x, y) ∈ C := by
  rw [abs_lt] at hx hy
  have top : (x, ε) ∈ C := by
    have := comb C hC (-ε) ε ε ε h2 h4 ((x + ε) / (2 * ε)) (by apply div_nonneg <;> linarith)
      (by rw [div_le_one (by linarith)]; linarith)
    convert this using 1
    apply Prod.ext
    · simp only; field_simp; ring
    · simp only; ring
  have bot : (x, -ε) ∈ C := by
    have := comb C hC (-ε) ε (-ε) (-ε) h1 h3 ((x + ε) / (2 * ε)) (by apply div_nonneg <;> linarith)
      (by rw [div_le_one (by linarith)]; linarith)
    convert this using 1
    apply Prod.ext
    · simp only; field_simp; ring
    · simp only; ring
  have := comb C hC x x (-ε) ε bot top ((y + ε) / (2 * ε)) (by apply div_nonneg <;> linarith)
      (by rw [div_le_one (by linarith)]; linarith)
  convert this using 1
  apply Prod.ext
  · simp only; ring
  · simp only; field_simp; ring

theorem interior_iff {n : ℕ} (p : Fin n → ℝ × ℝ) :
    (0 : ℝ × ℝ) ∈ interior (convexHull ℝ (range p)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ),
          HasConvexWeights p univ (u, v) := by
  simp only [hcw_iff, image_univ]
  constructor
  · intro h
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
    obtain ⟨δ, hδ, hsub⟩ := h
    refine ⟨δ / 2, by linarith, ?_⟩
    intro u hu v hv
    apply hsub
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    have hu' : ‖u‖ = δ / 2 := by
      rcases hu with rfl | rfl
      · rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by linarith)]
      · rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hv' : ‖v‖ = δ / 2 := by
      rcases hv with rfl | rfl
      · rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by linarith)]
      · rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    simp only [hu', hv', max_self]
    linarith
  · rintro ⟨ε, hε, h⟩
    rw [mem_interior_iff_mem_nhds]
    apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ × ℝ) hε)
    rintro ⟨x, y⟩ hxy
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hxy
    exact square _ (convex_convexHull ℝ _) ε hε
      (h _ (by simp) _ (by simp)) (h _ (by simp) _ (by simp))
      (h _ (by simp) _ (by simp)) (h _ (by simp) _ (by simp)) x y hxy.1 hxy.2

theorem aux : ∀ (n : ℕ) (r : Fin n → NNReal) (θ : Fin n → ℝ),
    let p := fun i => polarPoint (r i) (θ i)
    (ConvexIndependent ℝ p ∧ (0 : ℝ × ℝ) ∈ interior (convexHull ℝ (range p))) ↔
      (∀ i, ¬ HasConvexWeights p (univ \ {i}) (p i)) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ),
          HasConvexWeights p univ (u, v) := by
  intro n r θ p
  rw [interior_iff p]
  apply and_congr_left
  intro _
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  simp only [hcw_iff]
  constructor
  · intro h i; exact h i univ
  · intro h i s hi
    exact h i (convexHull_mono (image_mono (sdiff_subset_sdiff_left (subset_univ s))) hi)

end OMA.W223f

theorem OMA.solution : type_of% @OMA.S_mo_278171.main := OMA.W223f.aux
