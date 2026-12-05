import OMAStatements.S_mo_206710
import Mathlib

namespace OMA.Aux206710

open MeasureTheory ProbabilityTheory

lemma subG_of_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hX : P.map X = gaussianReal 0 1) : HasSubgaussianMGF X 1 P := by
  have hX_meas : AEMeasurable X P := aemeasurable_of_map_neZero (by rw [hX]; infer_instance)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
    rw [← hX] at h
    exact (integrable_map_measure (by fun_prop) hX_meas).1 h
  · rw [mgf_gaussianReal hX t]
    simp

lemma subG_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {c c' : NNReal}
    (h : HasSubgaussianMGF X c P) (hc : c ≤ c') : HasSubgaussianMGF X c' P :=
  ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 (by
    have hcc : (c : ℝ) ≤ c' := by exact_mod_cast hc
    have ht : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith))⟩

def sqNN (r : ℝ) : NNReal := ⟨r ^ 2, sq_nonneg r⟩

lemma coe_sqNN (r : ℝ) : ((sqNN r : NNReal) : ℝ) = r ^ 2 := rfl

lemma row_subG {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (Z : Fin m → Ω → ℝ) (hZ : ∀ j, P.map (Z j) = gaussianReal 0 1)
    (hind : iIndepFun Z P) (v : Fin m → ℝ) (ε : ℝ)
    (hv : ∑ j, v j ^ 2 ≤ ε ^ 2) :
    HasSubgaussianMGF (fun ω => ∑ j, Z j ω * v j) (sqNN ε) P := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (fun ω => v j * Z j ω) (sqNN (v j) * 1) P :=
    fun j _ => (subG_of_gaussian P (Z j) (hZ j)).const_mul (v j)
  have hind' : iIndepFun (fun j => fun ω => v j * Z j ω) P :=
    hind.comp (fun j x => v j * x) (fun j => by fun_prop)
  have h2 := HasSubgaussianMGF.sum_of_iIndepFun hind' h1
  have h3 : HasSubgaussianMGF (fun ω => ∑ j, Z j ω * v j)
      (∑ j, sqNN (v j) * 1) P :=
    h2.congr (ae_of_all _ fun ω => Finset.sum_congr rfl fun j _ => mul_comm _ _)
  refine subG_mono h3 ?_
  rw [← NNReal.coe_le_coe]
  simpa [coe_sqNN] using hv

end OMA.Aux206710

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_206710.main := by
  intro Ω _ P _ n m X hX hind v ε δ hε hδ hv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hempty : {ω | δ ≤ Real.sqrt (∑ i : Fin 0, (∑ j, X i j ω * v j) ^ 2)} = ∅ := by
      ext ω
      simp [hδ]
    rw [hempty]
    simp
  have hv2 : ∑ j, v j ^ 2 ≤ ε ^ 2 := (Real.sqrt_le_left hε.le).1 hv
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ / Real.sqrt n := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos hδ hsn
  have ht2 : t ^ 2 = δ ^ 2 / n := by rw [ht, div_pow, Real.sq_sqrt hn'.le]
  obtain ⟨Y, hYdef⟩ : ∃ Y : Fin n → Ω → ℝ, Y = fun i ω => ∑ j, X i j ω * v j := ⟨_, rfl⟩
  have hY : ∀ i, HasSubgaussianMGF (Y i) (OMA.Aux206710.sqNN ε) P := by
    intro i
    rw [hYdef]
    exact OMA.Aux206710.row_subG P m (X i) (hX i)
      (hind.precomp (g := fun j => (i, j)) (fun a b h => by simpa using h)) v ε hv2
  have hbound : ∀ i, P.real ({ω | t ≤ Y i ω} ∪ {ω | t ≤ -Y i ω}) ≤
      2 * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
    intro i
    have e : -t ^ 2 / (2 * ε ^ 2) = -δ ^ 2 / (2 * n * ε ^ 2) := by
      rw [ht2]
      field_simp
    have h1 : P.real {ω | t ≤ Y i ω} ≤ Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
      rw [← e, ← OMA.Aux206710.coe_sqNN ε]
      exact (hY i).measure_ge_le ht0.le
    have h2' : P.real {ω | t ≤ -Y i ω} ≤ Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
      rw [← e, ← OMA.Aux206710.coe_sqNN ε]
      exact (hY i).neg.measure_ge_le ht0.le
    have h3 := measureReal_union_le (μ := P) {ω | t ≤ Y i ω} {ω | t ≤ -Y i ω}
    linarith
  have hsub : {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)} ⊆
      ⋃ i, ({ω | t ≤ Y i ω} ∪ {ω | t ≤ -Y i ω}) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_le] at hcon
    have hlt : ∑ i, (Y i ω) ^ 2 < ∑ _i : Fin n, t ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      · intro i _
        have h := hcon i
        nlinarith [h.1, h.2]
    have hsum : ∑ _i : Fin n, t ^ 2 = δ ^ 2 := by
      rw [ht2]
      simp
      field_simp
    have hlt2 : Real.sqrt (∑ i, (Y i ω) ^ 2) < δ := by
      rw [Real.sqrt_lt' hδ]
      linarith
    have hω' : δ ≤ Real.sqrt (∑ i, (Y i ω) ^ 2) := by
      rw [hYdef]
      exact hω
    exact absurd hω' (not_le.2 hlt2)
  calc P.real {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)}
      ≤ P.real (⋃ i, ({ω | t ≤ Y i ω} ∪ {ω | t ≤ -Y i ω})) := measureReal_mono hsub
    _ ≤ ∑ i, P.real ({ω | t ≤ Y i ω} ∪ {ω | t ≤ -Y i ω}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, 2 * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = 2 * n * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2)) := by
        simp
        ring
