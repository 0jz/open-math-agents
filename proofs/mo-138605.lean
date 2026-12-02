import OMAStatements.S_mo_138605
import Mathlib

namespace OMA.W245_138605

open MeasureTheory

noncomputable def μ0 : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure μ0 := by unfold μ0; infer_instance

def F0 : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := fun n => if n < 3 then ⊥ else ⊤
  mono' := by
    intro i j hij
    dsimp only
    split_ifs with h1 h2 <;> first | exact bot_le | exact le_rfl | omega
  le' := by
    intro i
    split_ifs
    · exact bot_le
    · exact le_rfl

def X0 (ω : Bool) : ℝ := if ω then 1 else -1

def Y0 (n : ℕ) (ω : Bool) : ℝ := if n < 3 then 0 else X0 ω

lemma int_X0 : ∫ ω, X0 ω ∂μ0 = 0 := by
  unfold μ0
  rw [PMF.integral_eq_sum]
  simp [X0, PMF.uniformOfFintype_apply]

lemma int_ind : ∫ ω, ({true} : Set Bool).indicator X0 ω ∂μ0 = 1 / 2 := by
  unfold μ0
  rw [PMF.integral_eq_sum]
  simp [X0, PMF.uniformOfFintype_apply]

lemma F_lt (n : ℕ) (h : n < 3) : F0 n = ⊥ := by
  show (if n < 3 then ⊥ else ⊤ : MeasurableSpace Bool) = ⊥; simp [h]

lemma F_ge (n : ℕ) (h : ¬ n < 3) : F0 n = ⊤ := by
  show (if n < 3 then ⊥ else ⊤ : MeasurableSpace Bool) = ⊤; simp [h]

lemma sup0 : Supermartingale Y0 F0 μ0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    by_cases h : n < 3
    · have : Y0 n = fun _ => (0:ℝ) := by funext ω; simp [Y0, h]
      rw [this]; exact stronglyMeasurable_const
    · rw [F_ge n h]
      exact (StronglyMeasurable.of_discrete : StronglyMeasurable (Y0 n))
  · intro i j hij
    by_cases hj : j < 3
    · have h1 : Y0 j = fun _ => (0:ℝ) := by funext ω; simp [Y0, hj]
      have hi : i < 3 := by omega
      have h2 : Y0 i = fun _ => (0:ℝ) := by funext ω; simp [Y0, hi]
      rw [h1, h2, condExp_const (F0.le i)]
    by_cases hi : i < 3
    · have : Y0 i = fun _ => (0:ℝ) := by funext ω; simp [Y0, hi]
      rw [this]
      have hY : Y0 j = X0 := by funext ω; simp [Y0, hj]
      rw [F_lt i hi, hY, condExp_bot, int_X0]
    · have hYj : Y0 j = X0 := by funext ω; simp [Y0, hj]
      have hYi : Y0 i = X0 := by funext ω; simp [Y0, hi]
      rw [hYj, hYi]
      have hm : F0 i = ⊤ := F_ge i hi
      rw [condExp_of_stronglyMeasurable (F0.le i) (by rw [hm]; exact (StronglyMeasurable.of_discrete : StronglyMeasurable X0))
        (Integrable.of_finite)]
  · intro i; exact Integrable.of_finite

end OMA.W245_138605

open MeasureTheory OMA.W245_138605 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138605.main) := by
  intro h
  have := h (Ω := Bool) μ0 F0 Y0 sup0 1 (fun _ => (2 : ℕ)) (fun _ => (3 : ℕ)) {true}
    (by norm_num) (isStoppingTime_const _ _) (isStoppingTime_const _ _)
    (fun _ => ⟨by exact_mod_cast (by norm_num : (1:ℕ) < 2), by exact_mod_cast (by norm_num : (1:ℕ) < 3)⟩)
    (fun _ => ⟨WithTop.coe_lt_top _, WithTop.coe_lt_top _⟩)
    (MeasurableSet.of_discrete) (fun _ _ => by exact_mod_cast (by norm_num : (2:ℕ) < 3))
    Integrable.of_finite Integrable.of_finite
  have hT : stoppedValue Y0 (fun _ => ((3 : ℕ) : WithTop ℕ)) = X0 := by
    refine (stoppedValue_const Y0 3).trans ?_; funext ω; simp [Y0]
  have hS : stoppedValue Y0 (fun _ => ((2 : ℕ) : WithTop ℕ)) = fun _ => 0 := by
    refine (stoppedValue_const Y0 2).trans ?_; funext ω; simp [Y0]
  rw [hT, hS, F_lt 1 (by norm_num), condExp_bot, condExp_bot, int_ind] at this
  have h2 : ∀ᵐ ω ∂μ0, (1/2 : ℝ) ≤ 0 := by
    filter_upwards [this] with ω hω
    simpa using hω
  rw [Filter.eventually_const] at h2
  norm_num at h2

