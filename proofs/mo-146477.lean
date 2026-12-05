import OMAStatements.S_mo_146477

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OMA.S_mo_146477

abbrev CounterSpace := lp (fun _ : ℕ => ℝ) 2

noncomputable abbrev basisVector (n : ℕ) : CounterSpace := lp.single 2 n 1

lemma counterSeparates : DualSeparatesPoints CounterSpace := by
  intro x y h
  apply ext_inner_left ℝ
  intro z
  simpa only [InnerProductSpace.toDual_apply_apply] using h (InnerProductSpace.toDual ℝ CounterSpace z)

lemma counterConstant {Ω V : Type} [MeasurableSpace Ω] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (μ : Measure Ω) [IsProbabilityMeasure μ] (x : V) :
    HasPettisIntegral μ (fun _ => x) x := by
  refine ⟨fun φ => integrable_const (φ x), ?_, ?_⟩
  · intro A hA
    refine ⟨μ.real A • x, ?_⟩
    intro φ
    simp [integral_const, smul_eq_mul]
  · intro φ
    simp

lemma counterRealizes {V : Type} [AddCommGroup V] [Module ℝ V] (a : ℕ → V) :
    ∃ m : ℕ → V, ∀ n, cesaroAvg m n = a n := by
  let S : ℕ → V := fun n => match n with
    | 0 => 0
    | k + 1 => ((k : ℝ) + 1) • a k
  let m : ℕ → V := fun n => S (n + 1) - S n
  have hm (n : ℕ) : (Finset.range n).sum m = S n := by
    induction n with
    | zero => simp [S]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp
  refine ⟨m, fun n => ?_⟩
  rw [cesaroAvg, hm]
  change ((n : ℝ) + 1)⁻¹ • (((n : ℝ) + 1) • a n) = a n
  rw [smul_smul, inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_smul]

lemma counterTendstoOfNormSq {E : Type*} [NormedAddCommGroup E] {a : ℕ → E}
    (h : Tendsto (fun n => ‖a n‖ ^ 2) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hh : ‖a n‖ ^ 2 < ε ^ 2 := hN n hn
  by_contra! hn'
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (add_nonneg (norm_nonneg (a n)) hε.le)]

lemma counterSumNormSq (π : Equiv.Perm ℕ) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, basisVector (π i)‖ ^ 2 = (N : ℝ) := by
  classical
  let s := (Finset.range N).map π.toEmbedding
  have h := lp.norm_sum_single (by norm_num : 0 < (2 : ENNReal).toReal)
    (fun _ : ℕ => (1 : ℝ)) s
  simpa [s, Finset.sum_map, basisVector, Real.rpow_natCast] using h

lemma counterRearranged (π : Equiv.Perm ℕ) :
    Tendsto (fun n => cesaroAvg (fun i => basisVector (π i)) n) atTop (𝓝 0) := by
  apply counterTendstoOfNormSq
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr (fun n => ?_)
  have hp : 0 < (n : ℝ) + 1 := by positivity
  dsimp only [cesaroAvg]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_pow, counterSumNormSq]
  push_cast
  field_simp

lemma counterWeak (φ : CounterSpace →L[ℝ] ℝ) :
    Tendsto (fun n => φ (basisVector n)) atTop (𝓝 0) := by
  let x := (InnerProductSpace.toDual ℝ CounterSpace).symm φ
  have he (n : ℕ) : φ (basisVector n) = x n := by
    rw [← InnerProductSpace.toDual_symm_apply, basisVector, lp.inner_single_right]
    simp [x]
  have hs := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  apply counterTendstoOfNormSq
  simpa [he, Real.rpow_natCast] using hs.tendsto_atTop_zero

lemma counterNotStrong : ¬ Tendsto basisVector atTop (𝓝 0) := by
  intro h
  have hnorm (n : ℕ) : ‖basisVector n‖ = 1 := by
    simp [basisVector, lp.norm_single (by norm_num : 0 < (2 : ENNReal))]
  have hh : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [hnorm, norm_zero] using h.norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)

end OMA.S_mo_146477

open OMA.S_mo_146477

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146477.main) := by
  intro h
  obtain ⟨m, hm⟩ := counterRealizes basisVector
  have ht := h (↑unitInterval) (volume : Measure ↑unitInterval) CounterSpace counterSeparates
    (fun n _ => m n) m 0 (fun n => counterConstant volume (m n))
    (fun n => counterConstant volume (cesaroAvg m n))
  simp only [hm, map_zero] at ht
  exact counterNotStrong (ht counterRearranged counterWeak)
