import OMAStatements.S_mo_135027
import Mathlib

namespace OMA.W235

open MeasureTheory

def Om : Type := ℕ → ℝ

def Large (A : Set Om) : Prop :=
  ∃ T : Set ℝ, T.Countable ∧ ∀ ω : Om, T ⊆ Set.range (show ℕ → ℝ from ω) → ω ∈ A

theorem large_univ : Large Set.univ := ⟨∅, Set.countable_empty, fun _ _ => trivial⟩

theorem Large.mono {A B : Set Om} (h : Large A) (hAB : A ⊆ B) : Large B := by
  obtain ⟨T, hT, h⟩ := h
  exact ⟨T, hT, fun ω hω => hAB (h ω hω)⟩

theorem large_iInter {A : ℕ → Set Om} (h : ∀ i, Large (A i)) : Large (⋂ i, A i) := by
  choose T hT hA using h
  refine ⟨⋃ i, T i, Set.countable_iUnion hT, fun ω hω => ?_⟩
  rw [Set.mem_iInter]
  intro i
  exact hA i ω ((Set.subset_iUnion T i).trans hω)

theorem not_large_both {A : Set Om} (h1 : Large A) (h2 : Large Aᶜ) : False := by
  obtain ⟨T, hT, hA⟩ := h1
  obtain ⟨S, hS, hB⟩ := h2
  have hc : (T ∪ S ∪ {0}).Countable := (hT.union hS).union (Set.countable_singleton 0)
  have hne : (T ∪ S ∪ {0}).Nonempty := ⟨0, Or.inr rfl⟩
  obtain ⟨f, hf⟩ := hc.exists_eq_range hne
  have e1 : T ⊆ Set.range f := by rw [← hf]; intro x hx; exact Or.inl (Or.inl hx)
  have e2 : S ⊆ Set.range f := by rw [← hf]; intro x hx; exact Or.inl (Or.inr hx)
  exact hB f e2 (hA f e1)

instance mOm : MeasurableSpace Om where
  MeasurableSet' A := Large A ∨ Large Aᶜ
  measurableSet_empty := Or.inr (by rw [Set.compl_empty]; exact large_univ)
  measurableSet_compl A h := by
    rcases h with h | h
    · exact Or.inr (by rw [compl_compl]; exact h)
    · exact Or.inl h
  measurableSet_iUnion f h := by
    by_cases hex : ∃ i, Large (f i)
    · obtain ⟨i, hi⟩ := hex
      exact Or.inl (hi.mono (Set.subset_iUnion f i))
    · right
      rw [Set.compl_iUnion]
      apply large_iInter
      intro i
      rcases h i with h | h
      · exact absurd ⟨i, h⟩ hex
      · exact h

theorem meas_iff (A : Set Om) : MeasurableSet A ↔ (Large A ∨ Large Aᶜ) := Iff.rfl

open Classical in
noncomputable def P : Measure Om :=
  Measure.ofMeasurable (fun A _ => if Large A then 1 else 0)
    (by
      rw [if_neg]
      intro h
      exact not_large_both h (by rw [Set.compl_empty]; exact large_univ))
    (by
      intro f hf hd
      by_cases hex : ∃ i, Large (f i)
      · obtain ⟨i, hi⟩ := hex
        rw [if_pos (hi.mono (Set.subset_iUnion f i))]
        rw [tsum_eq_single i]
        · rw [if_pos hi]
        · intro j hj
          rw [if_neg]
          intro hl
          apply not_large_both hi
          apply hl.mono
          intro ω hω hω'
          exact Set.disjoint_left.mp (hd hj) hω hω'
      · have hall : ∀ i, Large (f i)ᶜ := by
          intro i
          rcases (meas_iff _).mp (hf i) with h | h
          · exact absurd ⟨i, h⟩ hex
          · exact h
        have hc : Large (⋃ i, f i)ᶜ := by
          rw [Set.compl_iUnion]; exact large_iInter hall
        rw [if_neg (fun h => not_large_both h hc)]
        have : ∀ i, (if Large (f i) then (1 : ENNReal) else 0) = 0 := by
          intro i
          rw [if_neg (fun h => hex ⟨i, h⟩)]
        simp [this])

theorem P_apply (A : Set Om) (hA : MeasurableSet A) :
    P A = (by classical exact if Large A then 1 else 0) := by
  unfold P
  rw [Measure.ofMeasurable_apply A hA]

instance : IsProbabilityMeasure P := ⟨by
  rw [P_apply _ MeasurableSet.univ]
  simp [large_univ]⟩

def hit (t : ℝ) : Set Om := {ω | t ∈ Set.range (show ℕ → ℝ from ω)}

theorem large_hit (t : ℝ) : Large (hit t) :=
  ⟨{t}, Set.countable_singleton t, fun _ hω => hω rfl⟩

theorem meas_hit (t : ℝ) : MeasurableSet (hit t) := Or.inl (large_hit t)

theorem P_hit_compl (t : ℝ) : P (hit t)ᶜ = 0 := by
  rw [P_apply _ (meas_hit t).compl]
  simp only [ite_eq_right_iff, one_ne_zero, imp_false]
  intro h
  exact not_large_both (large_hit t) h

open Classical in
noncomputable def xx (ω : Om) (t : ℝ) : ℝ := if ω ∈ hit t then 0 else 1

theorem xx_meas (t : ℝ) : Measurable (fun ω => xx ω t) := by
  unfold xx
  exact Measurable.ite (meas_hit t) measurable_const measurable_const

theorem xx_ae (t : ℝ) : ∀ᵐ ω ∂P, xx ω t = 0 := by
  rw [ae_iff]
  apply measure_mono_null _ (P_hit_compl t)
  intro ω hω hh
  apply hω
  show xx ω t = 0
  unfold xx
  rw [if_pos hh]

noncomputable abbrev mu : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

noncomputable def cc : Lp ℝ 2 mu := Lp.const 2 mu (1 : ℝ)

theorem cc_ae (ω : Om) : (fun t => cc t) =ᵐ[mu] xx ω := by
  have h1 : (⇑cc : ℝ → ℝ) =ᵐ[mu] Function.const ℝ (1 : ℝ) := Lp.coeFn_const 2 mu (1 : ℝ)
  have h2 : ∀ᵐ t ∂mu, xx ω t = 1 := by
    rw [ae_iff]
    have hcount : (Set.range (show ℕ → ℝ from ω)).Countable := Set.countable_range _
    have h0 : (volume : Measure ℝ) (Set.range (show ℕ → ℝ from ω)) = 0 := hcount.measure_zero _
    have h3 : mu (Set.range (show ℕ → ℝ from ω)) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans h0.le)
    apply measure_mono_null _ h3
    intro t ht
    by_contra hn
    apply ht
    unfold xx
    rw [if_neg]
    exact hn
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1, ht2]
  rfl

theorem cc_norm : ‖cc‖ = 1 := by
  unfold cc
  rw [Lp.norm_const']
  · simp
  · norm_num
  · norm_num

noncomputable def ff : BoundedContinuousFunction (Lp ℝ 2 mu) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => min ‖y‖ 1)
    (by fun_prop) 1 (by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_right _ _)

end OMA.W235

open MeasureTheory Filter Set in
open scoped Topology ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_135027.main := by
  intro h
  have h2 := h OMA.W235.Om OMA.W235.P 0 1 (fun _ _ _ => 0) OMA.W235.xx
    (fun _ _ => 0) (fun _ => OMA.W235.cc)
    (fun _ => @measurable_const _ _ (borel _) _ _)
    (@measurable_const _ _ (borel _) _ _)
    (fun _ _ _ => measurable_const)
    (fun t _ => OMA.W235.xx_meas t)
    (fun _ _ => Lp.coeFn_zero ℝ 2 _)
    (fun ω => OMA.W235.cc_ae ω)
    (by
      intro k t g
      have : (∫ ω, g (fun i => OMA.W235.xx ω (t i : ℝ)) ∂OMA.W235.P)
          = ∫ ω, g (fun _ => (0 : ℝ)) ∂OMA.W235.P := by
        apply integral_congr_ae
        have hall : ∀ᵐ ω ∂OMA.W235.P, ∀ i, OMA.W235.xx ω (t i : ℝ) = 0 :=
          ae_all_iff.mpr (fun i => OMA.W235.xx_ae _)
        filter_upwards [hall] with ω hω
        congr 1
        funext i
        exact hω i
      rw [this]
      exact tendsto_const_nhds)
    (by
      intro ε hε
      refine ⟨{0}, isCompact_singleton, fun n => ?_⟩
      have : ((fun _ : OMA.W235.Om => (0 : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) ⁻¹' {0})
          = Set.univ := by
        ext; simp
      rw [this, measure_univ]
      simp [hε])
    OMA.W235.ff
  simp only [integral_const, probReal_univ, one_smul] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  unfold OMA.W235.ff at h3
  simp [OMA.W235.cc_norm] at h3
