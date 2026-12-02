import OMAStatements.S_mo_378422
import Mathlib

namespace OMA.W236

noncomputable def g0 : ZeroAtInftyContinuousMap ℝ ℂ where
  toFun x := ((1 / (1 + x ^ 2) : ℝ) : ℂ)
  continuous_toFun := by
    apply Complex.continuous_ofReal.comp
    apply Continuous.div continuous_const (by fun_prop)
    intro x; positivity
  zero_at_infty' := by
    have h2 : Filter.Tendsto (fun x : ℝ => ‖x‖) (Filter.cocompact ℝ) Filter.atTop :=
      tendsto_norm_cocompact_atTop
    have h1 : Filter.Tendsto (fun x : ℝ => 1 + x ^ 2) (Filter.cocompact ℝ) Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun x => ?_) h2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have h : Filter.Tendsto (fun x : ℝ => (1 / (1 + x ^ 2) : ℝ)) (Filter.cocompact ℝ) (nhds 0) := by
      refine h1.inv_tendsto_atTop.congr (fun x => ?_)
      simp
    have h3 := (Complex.continuous_ofReal.tendsto 0).comp h
    exact h3

theorem g0_ne (x : ℝ) : g0 x ≠ 0 := by
  show ((1 / (1 + x ^ 2) : ℝ) : ℂ) ≠ 0
  have : (1 / (1 + x ^ 2) : ℝ) ≠ 0 := by positivity
  exact_mod_cast this

theorem proj_zero (f : ZeroAtInftyContinuousMap ℝ ℂ) (h : f * f = f) : f = 0 := by
  have hpt : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x
    have := congrArg (fun k : ZeroAtInftyContinuousMap ℝ ℂ => k x) h
    simp only [ZeroAtInftyContinuousMap.mul_apply] at this
    by_cases h0 : f x = 0
    · exact Or.inl h0
    · right; exact mul_left_cancel₀ h0 (by rw [this, mul_one])
  -- norm is continuous, takes values in {0,1}, tends to 0
  have hc : Continuous fun x => ‖f x‖ := continuous_norm.comp f.continuous
  have hn : ∀ x, ‖f x‖ = 0 ∨ ‖f x‖ = 1 := by
    intro x; rcases hpt x with h | h <;> simp [h]
  have ht : Filter.Tendsto (fun x => ‖f x‖) (Filter.cocompact ℝ) (nhds 0) := by
    simpa using (f.zero_at_infty').norm
  have hev : ∀ᶠ x in Filter.cocompact ℝ, ‖f x‖ < 1 / 2 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨x0, hx0⟩ := hev.exists
  have hx00 : ‖f x0‖ = 0 := by
    rcases hn x0 with h | h
    · exact h
    · rw [h] at hx0; norm_num at hx0
  ext x
  by_contra hx
  have hx1 : ‖f x‖ = 1 := by
    rcases hn x with h | h
    · exact absurd (norm_eq_zero.mp h) hx
    · exact h
  have hpre : IsPreconnected (Set.univ : Set ℝ) := isPreconnected_univ
  have := hpre.intermediate_value₂ (Set.mem_univ x0) (Set.mem_univ x) hc.continuousOn
    (continuousOn_const (c := (1 / 2 : ℝ))) (by rw [hx00]; norm_num) (by rw [hx1]; norm_num)
  obtain ⟨y, -, hy⟩ := this
  rcases hn y with h | h <;> rw [h] at hy <;> norm_num at hy

end OMA.W236

open OMA.W236 in
theorem OMA.solution : type_of% @OMA.S_mo_378422.main := by
  refine ⟨ℂ × ZeroAtInftyContinuousMap ℝ ℂ, inferInstance, ?_⟩
  have hP : {p : ℂ × ZeroAtInftyContinuousMap ℝ ℂ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ¬ (∀ a : ℂ × ZeroAtInftyContinuousMap ℝ ℂ, p * a = a ∧ a * p = a)} = {((1 : ℂ), 0)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h2, h3, -⟩
      obtain ⟨c, f⟩ := p
      have hf : f = 0 := proj_zero f (congrArg Prod.snd h2)
      have hc : c * c = c := congrArg Prod.fst h2
      subst hf
      have hc0 : c ≠ 0 := by
        intro h; apply h3; rw [h]; rfl
      have : c = 1 := mul_left_cancel₀ hc0 (by rw [hc, mul_one])
      rw [this]
    · rintro rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [IsSelfAdjoint]; ext <;> simp
      · ext <;> simp
      · intro h; have := congrArg Prod.fst h; simp at this
      · intro h
        have := congrArg Prod.snd (h ((0 : ℂ), g0)).1
        simp only [Prod.mk_mul_mk, zero_mul] at this
        have h1 := congrArg (fun k : ZeroAtInftyContinuousMap ℝ ℂ => k 0) this
        exact g0_ne 0 h1.symm
  show (¬ ∃ f : NonUnitalStarAlgHom ℂ (ℂ × ZeroAtInftyContinuousMap ℝ ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
      Function.Bijective f) ∧ Set.Nonempty {p : ℂ × ZeroAtInftyContinuousMap ℝ ℂ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ¬ (∀ a : ℂ × ZeroAtInftyContinuousMap ℝ ℂ, p * a = a ∧ a * p = a)} ∧ IsCompact {p : ℂ × ZeroAtInftyContinuousMap ℝ ℂ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ¬ (∀ a : ℂ × ZeroAtInftyContinuousMap ℝ ℂ, p * a = a ∧ a * p = a)} ∧ IsConnected {p : ℂ × ZeroAtInftyContinuousMap ℝ ℂ | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ¬ (∀ a : ℂ × ZeroAtInftyContinuousMap ℝ ℂ, p * a = a ∧ a * p = a)}
  rw [hP]
  refine ⟨?_, Set.singleton_nonempty _, isCompact_singleton, isConnected_singleton⟩
  rintro ⟨f, hf⟩
  obtain ⟨a, ha⟩ := hf.2 (Matrix.single 0 1 1)
  obtain ⟨b, hb⟩ := hf.2 (Matrix.single 1 0 1)
  have h1 : f (a * b) = f (b * a) := by rw [mul_comm]
  rw [map_mul, map_mul, ha, hb] at h1
  have := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Matrix.single] at this
