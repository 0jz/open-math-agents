import OMAStatements.S_mo_431922
import Mathlib

namespace W212C
open Set MeasureTheory Filter OMA.S_mo_431922
open scoped Topology

lemma odd_zero (h : ℝ → ℝ) (he : ∀ x, h (-x) = h x) : (∫ x in (-1 : ℝ)..1, x * h x) = 0 := by
  have h1 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (fun x => x * h x)
  simp only [neg_neg, he] at h1
  have h2 : (∫ x in (-1 : ℝ)..1, -x * h x) = -(∫ x in (-1 : ℝ)..1, x * h x) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  linarith

lemma iter_zero (β : ℝ) (f : ℝ → ℝ) (x : ℝ) (hx : f x = 0) (n : ℕ) : (step β)^[n] f x = 0 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [step]
    rw [ih]; ring

lemma not_weak (β : ℝ) (f φ : ℝ → ℝ) (a : ℝ) (hφ : ContinuousOn φ OMA.S_mo_431922.I)
    (hz : ∀ x, φ x * f x = 0) (ha : φ a ≠ 0) : ¬ WeakLimit β f a := by
  intro hw
  have h := hw φ hφ
  have h0 : (fun n : ℕ => ∫ x in (-1 : ℝ)..1, φ x * (step β)^[n] f x) = fun _ => 0 := by
    funext n
    have : (fun x => φ x * (step β)^[n] f x) = fun _ => 0 := by
      funext x
      rcases mul_eq_zero.mp (hz x) with h1 | h1
      · rw [h1, zero_mul]
      · rw [iter_zero β f x h1 n, mul_zero]
    rw [this]; simp
  rw [h0] at h
  exact ha (tendsto_nhds_unique h tendsto_const_nhds)

noncomputable def f3 (x : ℝ) : ℝ := max 0 (8 * x - 4)

lemma f3_int : (∫ x in (-1 : ℝ)..1, f3 x) = 1 := by
  have hc : Continuous f3 := by unfold f3; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1/2 : ℝ))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : (∫ x in (-1 : ℝ)..(1/2), f3 x) = ∫ x in (-1 : ℝ)..(1/2), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [f3]
    exact max_eq_left (by linarith [hx.2])
  have e2 : (∫ x in (1/2 : ℝ)..1, f3 x) = ∫ x in (1/2 : ℝ)..1, (8 * x - 4) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [f3]
    exact max_eq_right (by linarith [hx.1])
  rw [e1, e2, intervalIntegral.integral_sub ((by fun_prop : Continuous fun x : ℝ => 8 * x).intervalIntegrable _ _)
    intervalIntegrable_const,
    intervalIntegral.integral_const_mul]
  simp
  norm_num

lemma dens3 : Density f3 :=
  ⟨fun x _ => le_max_left _ _, (by unfold f3; fun_prop : Continuous f3).intervalIntegrable _ _,
    f3_int⟩

lemma dens4 : Density (fun x => f3 (-x)) := by
  refine ⟨fun x _ => le_max_left _ _,
    ((by unfold f3; fun_prop : Continuous f3).comp continuous_neg).intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_comp_neg (fun x => f3 x)]
  simpa using f3_int

lemma densc : Density (fun _ => (1/2 : ℝ)) := by
  refine ⟨fun x _ => by norm_num, intervalIntegrable_const, ?_⟩
  simp; norm_num

lemma mean_c : mean (fun _ => (1/2 : ℝ)) = 0 := odd_zero _ (fun _ => rfl)

lemma mean_step_c (β : ℝ) : mean (step β (fun _ => (1/2 : ℝ))) = 0 := by
  apply odd_zero
  intro x
  simp only [step, mean_c, mul_zero, zero_sub, neg_neg]
  rw [min_comm, max_comm]

end W212C

open W212C in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431922.main) := by
  intro h
  rcases h with h | h | h | h
  · have := h (1/2) (by norm_num) (by norm_num) _ densc
    rw [mean_c, mean_step_c] at this
    exact lt_irrefl _ this
  · have := h 2 (by norm_num) _ densc
    rw [mean_c, mean_step_c] at this
    exact lt_irrefl _ this
  · refine not_weak (1/2) f3 (fun x => max 0 (1/2 - x)) 0 (by fun_prop) ?_ (by norm_num)
      (h (1/2) (by norm_num) (by norm_num) _ dens3)
    intro x
    unfold f3
    rcases le_total x (1/2) with hx | hx
    · rw [max_eq_left (by linarith : 8 * x - 4 ≤ 0)]; ring
    · rw [max_eq_left (by linarith : 1/2 - x ≤ 0)]; ring
  · refine not_weak 2 (fun x => f3 (-x)) (fun x => max 0 (x - 1/2)) 1 (by fun_prop) ?_
      (by norm_num) (h 2 (by norm_num) _ dens4)
    intro x
    unfold f3
    rcases le_total x (-1/2) with hx | hx
    · rw [max_eq_left (by linarith : x - 1/2 ≤ 0)]; ring
    · rw [max_eq_left (by linarith : 8 * -x - 4 ≤ 0)]; ring
