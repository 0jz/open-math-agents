import OMAStatements.S_mo_289994
import Mathlib

open scoped NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_289994.main := by
  intro P Y _ _ _ T x₀ y₀ K r hK hr hfix hL hC
  letI : Nonempty Y := ⟨y₀⟩
  have hc (x : P) : ContractingWith K (T x) := ⟨hK, hL x⟩
  let g := fun x => ContractingWith.fixedPoint (T x) (hc x)
  have hg (x : P) : T x (g x) = g x := (hc x).fixedPoint_isFixedPt
  have hk' : (K : ℝ) < 1 := by exact_mod_cast hK
  have hd := sub_pos.mpr hk'
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have H := Metric.tendsto_nhds.mp ((hC (g a)).continuousAt (x := a)) (ε * (1 - (K : ℝ))) (mul_pos he hd)
    filter_upwards [H] with x hx
    change dist (T x (g a)) (T a (g a)) < _ at hx
    rw [hg] at hx
    rw [dist_comm] at hx ⊢
    exact lt_of_le_of_lt ((hc x).dist_fixedPoint_le (g a)) ((div_lt_iff₀ hd).mpr hx)
  have h₀ : y₀ = g x₀ := (hc x₀).fixedPoint_unique hfix
  refine ⟨g ⁻¹' Metric.ball y₀ r, Metric.isOpen_ball.preimage cg, ?_, fun x => g x, cg.comp continuous_subtype_val, ?_⟩
  · change dist (g x₀) y₀ < r
    simpa [← h₀] using hr
  · intro x y
    constructor
    · intro h
      exact (hc x).fixedPoint_unique h.2
    · rintro rfl
      exact ⟨Metric.ball_subset_closedBall x.property, hg x⟩
