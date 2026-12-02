import OMAStatements.S_mo_283083
import Mathlib

namespace OMA.W262h
open MeasureTheory Set OMA.S_mo_283083
open scoped NNReal ENNReal

universe u

variable {S : Type u} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

abbrev Pm (Q : S → ProbabilityMeasure (Path S)) (x : S) : Measure (Path S) :=
  (Q x : Measure (Path S))

lemma meas_at (t : ℝ≥0) : Measurable (atTime (S := S) t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma meas_set (D : Set S) : MeasurableSet D := D.to_countable.measurableSet

lemma past_at (t s : ℝ≥0) (hs : s ≤ t) (D : Set S) :
    MeasurableSet[Past t] {w : Path S | atTime s w ∈ D} :=
  (le_iSup (fun s : Iic t => MeasurableSpace.comap (atTime (S := S) s) inferInstance) ⟨s, hs⟩) _
    ⟨D, meas_set D, rfl⟩

lemma past_le (t : ℝ≥0) (A : Set (Path S)) (hA : MeasurableSet[Past t] A) : MeasurableSet A := by
  have h : Past (S := S) t ≤ (inferInstance : MeasurableSpace (Path S)) :=
    iSup_le (fun s => (meas_at (S := S) s).comap_le)
  exact h _ hA

noncomputable def DD : Set ℝ≥0 := (TopologicalSpace.exists_countable_dense ℝ≥0).choose

lemma DD_c : DD.Countable := (TopologicalSpace.exists_countable_dense ℝ≥0).choose_spec.1
lemma DD_d : Dense DD := (TopologicalSpace.exists_countable_dense ℝ≥0).choose_spec.2

lemma dense_hit (w : Path S) (t : ℝ≥0) : ∃ q ∈ DD, atTime q w = atTime t w := by
  obtain ⟨e, he, h⟩ := w.2 t
  obtain ⟨q, hqD, hq⟩ := DD_d.exists_mem_open (isOpen_Ioo (a := t) (b := t + e))
    (nonempty_Ioo.2 (lt_add_of_pos_right t he))
  refine ⟨q, hqD, ?_⟩
  have h1 : q - t < e := by
    rw [tsub_lt_iff_left hq.1.le]; exact hq.2
  have h2 := h (q - t) h1
  rw [add_tsub_cancel_of_le hq.1.le] at h2
  exact h2

def Nv (zero : S) : Set (Path S) := {w | ∀ t, atTime t w ≠ zero}

lemma Nv_eq (zero : S) : Nv zero = ⋂ q ∈ DD, {w : Path S | atTime q w ∈ ({zero}ᶜ : Set S)} := by
  ext w
  simp only [Nv, mem_setOf_eq, mem_iInter, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro h q _; exact h q
  · intro h t
    obtain ⟨q, hq, e⟩ := dense_hit w t
    rw [← e]; exact h q hq

lemma Nv_meas (zero : S) : MeasurableSet (Nv zero) := by
  rw [Nv_eq]
  exact MeasurableSet.biInter DD_c (fun q _ => (meas_at q) (meas_set _))

lemma hits_eq (zero : S) : Hits ({zero} : Set S) = (Nv zero)ᶜ := by
  ext w
  simp [Hits, Nv]

lemma Nv_shift (zero : S) (t : ℝ≥0) : Nv zero ⊆ shift t ⁻¹' Nv zero := by
  intro w hw s
  exact hw (t + s)

lemma markov_bd (Q : S → ProbabilityMeasure (Path S)) (hQ : IsJumpMarkov Q) (zero : S)
    (κ : ℝ≥0∞) (D : Set S) (hκ : ∀ y ∈ D, Pm Q y (Nv zero) ≤ κ) (x : S) (t : ℝ≥0)
    (A : Set (Path S)) (hA : MeasurableSet[Past t] A) (hAD : A ⊆ {w | atTime t w ∈ D}) :
    Pm Q x (A ∩ shift t ⁻¹' Nv zero) ≤ κ * Pm Q x A := by
  have h1 := hQ.2.2 x t A (Nv zero) hA (Nv_meas zero)
  have h2 := hQ.2.2 x t A univ hA MeasurableSet.univ
  simp only [preimage_univ, inter_univ, measure_univ, mul_one] at h2
  show (Q x : Measure (Path S)) (A ∩ shift t ⁻¹' Nv zero) ≤ κ * (Q x : Measure (Path S)) A
  rw [h1, h2, mul_comm, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hy : y ∈ D
  · exact mul_le_mul_right (hκ y hy) _
  · have : A ∩ {w | atTime t w = y} = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro hw e
      exact hy (e ▸ hAD hw)
    rw [this]; simp

def HF (C : Finset S) (F : Finset ℝ≥0) : Set (Path S) := {w | ∃ q ∈ F, atTime q w ∈ (C : Set S)}

lemma HF_eq (C : Finset S) (F : Finset ℝ≥0) :
    HF C F = ⋃ q ∈ F, {w : Path S | atTime q w ∈ (C : Set S)} := by
  ext w; simp [HF]

lemma HF_meas (C : Finset S) (F : Finset ℝ≥0) : MeasurableSet (HF C F) := by
  rw [HF_eq]
  exact Finset.measurableSet_biUnion F (fun q _ => (meas_at q) (meas_set _))

lemma LF (Q : S → ProbabilityMeasure (Path S)) (hQ : IsJumpMarkov Q) (zero : S)
    (κ : ℝ≥0∞) (C : Finset S) (hκ : ∀ y ∈ C, Pm Q y (Nv zero) ≤ κ) (x : S) (F : Finset ℝ≥0) :
    Pm Q x (Nv zero ∩ HF C F) ≤ κ * Pm Q x (HF C F) := by
  induction F using Finset.induction_on_max with
  | empty =>
    have : HF C (∅ : Finset ℝ≥0) = ∅ := by ext w; simp [HF]
    rw [this]; simp
  | insert a F hlt ih =>
    have hAp : MeasurableSet[Past a] ({w : Path S | atTime a w ∈ (C : Set S)} \ HF C F) := by
      refine MeasurableSet.diff (past_at a a le_rfl _) ?_
      rw [HF_eq]
      exact Finset.measurableSet_biUnion F (fun q hq => past_at a q (hlt q hq).le _)
    have hun : HF C (insert a F) = HF C F ∪ ({w : Path S | atTime a w ∈ (C : Set S)} \ HF C F) := by
      ext w
      simp only [HF, Finset.mem_insert, mem_setOf_eq, mem_union, mem_diff]
      constructor
      · rintro ⟨q, hq | hq, hc⟩
        · subst hq
          by_cases h : ∃ q ∈ F, atTime q w ∈ (C : Set S)
          · exact Or.inl h
          · exact Or.inr ⟨hc, h⟩
        · exact Or.inl ⟨q, hq, hc⟩
      · rintro (⟨q, hq, hc⟩ | ⟨hc, _⟩)
        · exact ⟨q, Or.inr hq, hc⟩
        · exact ⟨a, Or.inl rfl, hc⟩
    have hdisj : Disjoint (HF C F) ({w : Path S | atTime a w ∈ (C : Set S)} \ HF C F) :=
      disjoint_sdiff_right
    have h3 : Pm Q x (Nv zero ∩ ({w : Path S | atTime a w ∈ (C : Set S)} \ HF C F)) ≤
        κ * Pm Q x ({w : Path S | atTime a w ∈ (C : Set S)} \ HF C F) := by
      refine le_trans (measure_mono ?_) (markov_bd Q hQ zero κ (C : Set S) hκ x a _ hAp
        (fun w hw => hw.1))
      intro w hw
      exact ⟨hw.2, Nv_shift zero a hw.1⟩
    rw [hun, measure_union hdisj (past_le a _ hAp), inter_union_distrib_left, mul_add]
    exact le_trans (measure_union_le _ _) (add_le_add ih h3)

lemma hitsC_eq (C : Finset S) (r : ℕ → ℝ≥0) (hr : DD = range r) :
    Hits (↑C : Set S) = ⋃ m : ℕ, HF C ((Finset.range m).image r) := by
  ext w
  simp only [Hits, HF, mem_setOf_eq, mem_iUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨q, hq, e⟩ := dense_hit w t
    rw [hr] at hq
    obtain ⟨i, rfl⟩ := hq
    exact ⟨i + 1, r i, ⟨i, Nat.lt_succ_self i, rfl⟩, e ▸ ht⟩
  · rintro ⟨m, q, _, hq⟩
    exact ⟨q, hq⟩

lemma claim1 (Q : S → ProbabilityMeasure (Path S)) (hQ : IsJumpMarkov Q) (zero : S)
    (κ : ℝ≥0∞) (C : Finset S) (hκ : ∀ y ∈ C, Pm Q y (Nv zero) ≤ κ)
    (hC : ∀ x ∉ C, Pm Q x (Hits (↑C : Set S)) = 1) (x : S) : Pm Q x (Nv zero) ≤ κ := by
  by_cases hx : x ∈ C
  · exact hκ x hx
  · have hne : DD.Nonempty := DD_d.nonempty
    obtain ⟨r, hr⟩ := DD_c.exists_eq_range hne
    have hH := hitsC_eq C r hr
    have hHm : MeasurableSet (Hits (↑C : Set S)) := by
      rw [hH]; exact MeasurableSet.iUnion (fun m => HF_meas C _)
    have h0 : Pm Q x (Hits (↑C : Set S))ᶜ = 0 := (prob_compl_eq_zero_iff hHm).2 (hC x hx)
    have hmono : Monotone (fun m : ℕ => Nv zero ∩ HF C ((Finset.range m).image r)) := by
      intro m m' hmm w hw
      refine ⟨hw.1, ?_⟩
      obtain ⟨q, hq, hqc⟩ := hw.2
      refine ⟨q, ?_, hqc⟩
      exact Finset.image_subset_image (Finset.range_mono hmm) hq
    have h1 : Pm Q x (Nv zero ∩ Hits (↑C : Set S)) ≤ κ := by
      rw [hH, inter_iUnion, hmono.measure_iUnion]
      apply iSup_le
      intro m
      refine le_trans (LF Q hQ zero κ C hκ x _) ?_
      calc κ * Pm Q x (HF C ((Finset.range m).image r)) ≤ κ * 1 :=
            mul_le_mul_right prob_le_one _
        _ = κ := mul_one κ
    calc Pm Q x (Nv zero) ≤ Pm Q x ((Nv zero ∩ Hits (↑C : Set S)) ∪ (Hits (↑C : Set S))ᶜ) := by
          apply measure_mono
          intro w hw
          by_cases h : w ∈ Hits (↑C : Set S)
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr h
      _ ≤ Pm Q x (Nv zero ∩ Hits (↑C : Set S)) + Pm Q x (Hits (↑C : Set S))ᶜ :=
          measure_union_le _ _
      _ ≤ κ := by rw [h0, add_zero]; exact h1

def An (zero : S) (n : ℕ) : Set (Path S) :=
  ⋂ q ∈ DD ∩ Iic (n : ℝ≥0), {w : Path S | atTime q w ∈ ({zero}ᶜ : Set S)}

lemma An_past (zero : S) (n : ℕ) : MeasurableSet[Past (n : ℝ≥0)] (An (S := S) zero n) := by
  unfold An
  exact @MeasurableSet.biInter _ _ (Past (n : ℝ≥0)) _ _ (DD_c.mono inter_subset_left)
    (fun q hq => past_at (n : ℝ≥0) q hq.2 _)

lemma An_anti (zero : S) : Antitone (An (S := S) zero) := by
  intro n m hnm w hw
  simp only [An, mem_iInter] at hw ⊢
  intro q hq
  exact hw q ⟨hq.1, mem_Iic.2 (le_trans (mem_Iic.1 hq.2) (by exact_mod_cast hnm))⟩

lemma An_inter (zero : S) : ⋂ n : ℕ, An (S := S) zero n = Nv zero := by
  rw [Nv_eq]
  ext w
  simp only [An, mem_iInter]
  constructor
  · intro h q hq
    obtain ⟨n, hn⟩ := exists_nat_ge q
    exact h n q ⟨hq, hn⟩
  · intro h n q hq
    exact h q hq.1

lemma claim2 (Q : S → ProbabilityMeasure (Path S)) (hQ : IsJumpMarkov Q) (zero : S)
    (κ : ℝ≥0∞) (hκ0 : κ ≠ 0) (hκ1 : κ < 1) (hκ : ∀ y, Pm Q y (Nv zero) ≤ κ) (x : S) :
    Pm Q x (Nv zero) = 0 := by
  have hstep : ∀ n : ℕ, Pm Q x (Nv zero) ≤ κ * Pm Q x (An zero n) := by
    intro n
    refine le_trans (measure_mono ?_) (markov_bd Q hQ zero κ univ (fun y _ => hκ y) x n _
      (An_past zero n) (fun w _ => mem_univ _))
    intro w hw
    refine ⟨?_, Nv_shift zero n hw⟩
    rw [← An_inter] at hw
    exact mem_iInter.1 hw n
  have hinf : Pm Q x (Nv zero) = ⨅ n : ℕ, Pm Q x (An zero n) := by
    rw [← An_inter zero]
    exact (An_anti zero).measure_iInter
      (fun n => (past_le _ _ (An_past zero n)).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  have hle : Pm Q x (Nv zero) ≤ κ * Pm Q x (Nv zero) := by
    conv_rhs => rw [hinf, ENNReal.mul_iInf_of_ne hκ0 (ne_top_of_lt hκ1)]
    exact le_iInf hstep
  by_contra hne
  have hfin : Pm Q x (Nv zero) ≠ ∞ := measure_ne_top _ _
  have hlt : κ * Pm Q x (Nv zero) < 1 * Pm Q x (Nv zero) :=
    ENNReal.mul_lt_mul_left hne hfin hκ1
  rw [one_mul] at hlt
  exact absurd hle (not_le.2 hlt)

theorem aux : ∀ (S : Type u) [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (zero : S) (Q : S → ProbabilityMeasure (Path S)) (C : Finset S),
      zero ∈ C →
      IsJumpMarkov Q →
      (Q zero : Measure (Path S)) {w | ∀ t, atTime t w = zero} = 1 →
      (∀ x ∉ C, (Q x : Measure (Path S)) (Hits (↑C : Set S)) = 1) →
      (∀ x ∈ C, 0 < (Q x : Measure (Path S)) (Hits {zero})) →
      ∀ x, (Q x : Measure (Path S)) (Hits {zero}) = 1 := by
  intro S _ _ _ zero Q C _ hQ _ hC hpos x
  have hg : ∀ y ∈ C, Pm Q y (Nv zero) < 1 := by
    intro y hy
    have h1 : Pm Q y (Nv zero) = 1 - Pm Q y (Hits {zero}) := by
      rw [hits_eq, prob_compl_eq_one_sub (Nv_meas zero)]
      rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h1]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hpos y hy).ne'
  have hk1 : max (C.sup (fun y => Pm Q y (Nv zero))) 2⁻¹ < 1 :=
    max_lt ((Finset.sup_lt_iff (by simp)).2 hg) ENNReal.one_half_lt_one
  have hk0 : max (C.sup (fun y => Pm Q y (Nv zero))) 2⁻¹ ≠ 0 := by
    have : (0 : ℝ≥0∞) < 2⁻¹ := by simp
    exact (lt_of_lt_of_le this (le_max_right _ _)).ne'
  have hkC : ∀ y ∈ C, Pm Q y (Nv zero) ≤ max (C.sup (fun y => Pm Q y (Nv zero))) 2⁻¹ :=
    fun y hy => le_max_of_le_left (Finset.le_sup (f := fun y => Pm Q y (Nv zero)) hy)
  have hall := claim1 Q hQ zero _ C hkC hC
  have hz := claim2 Q hQ zero _ hk0 hk1 hall x
  rw [hits_eq]
  exact (prob_compl_eq_one_iff (Nv_meas zero)).2 hz

end OMA.W262h

theorem OMA.solution : type_of% @OMA.S_mo_283083.main := OMA.W262h.aux
