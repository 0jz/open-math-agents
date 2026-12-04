import OMAStatements.S_arxiv_2507_15589

open MeasureTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hmeas h01 hp
  let A : Fin N → Set Ω := fun i => {w | X i w = 1}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i => hmeas i (measurableSet_singleton 1)
  have hX_eq : ∀ i, X i = (A i).indicator (1 : Ω → ℝ) := by
    intro i
    funext w
    rcases h01 i w with h0 | h1
    · have hnot : w ∉ A i := by simp [A, h0]
      simp [Set.indicator_of_notMem hnot, h0]
    · have hmem : w ∈ A i := h1
      simp [Set.indicator_of_mem hmem, h1]
  have hX_int : ∀ i, Integrable (X i) μ := by
    intro i
    rw [hX_eq i]
    exact (integrable_const (1 : ℝ)).indicator (hA_meas i)
  have hX_integral : ∀ i, ∫ w, X i w ∂μ = μ.real (A i) := by
    intro i
    rw [hX_eq i]
    exact integral_indicator_one (hA_meas i)
  let E : Set Ω := {w | r * (N : ℝ) ≤ ∑ i, X i w}
  have hS_meas : Measurable (fun w => ∑ i : Fin N, X i w) :=
    Finset.measurable_sum Finset.univ (fun i _ => hmeas i)
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hS_meas
  let U : Ω → ℝ := fun w => (N : ℝ) * E.indicator (1 : Ω → ℝ) w + r * (N : ℝ)
  have hU_int : Integrable U μ :=
    (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul (N : ℝ)).add (integrable_const _)
  have hS_int : Integrable (fun w => ∑ i : Fin N, X i w) μ :=
    integrable_finset_sum Finset.univ (fun i _ => hX_int i)
  have hS_le_U : ∀ w, (∑ i : Fin N, X i w) ≤ U w := by
    intro w
    dsimp only [U]
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      simp only [Pi.one_apply, mul_one]
      have hsum_le : (∑ i : Fin N, X i w) ≤ (N : ℝ) := by
        calc (∑ i : Fin N, X i w) ≤ ∑ _i : Fin N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rcases h01 i w with h0 | h1 <;> linarith
          _ = (N : ℝ) := by simp
      have hrN : 0 ≤ r * (N : ℝ) := mul_nonneg hr (Nat.cast_nonneg N)
      linarith
    · rw [Set.indicator_of_notMem hw, mul_zero, zero_add]
      exact (not_le.mp hw).le
  have hmono : (∫ w, (∑ i : Fin N, X i w) ∂μ) ≤ ∫ w, U w ∂μ :=
    integral_mono hS_int hU_int hS_le_U
  have hLHS : (N : ℝ) * p ≤ ∫ w, (∑ i : Fin N, X i w) ∂μ := by
    rw [integral_finset_sum Finset.univ (fun i _ => hX_int i)]
    calc (N : ℝ) * p = ∑ _i : Fin N, p := by simp
      _ ≤ ∑ i : Fin N, μ.real (A i) := Finset.sum_le_sum fun i _ => hp i
      _ = ∑ i : Fin N, ∫ w, X i w ∂μ := Finset.sum_congr rfl fun i _ => (hX_integral i).symm
  have hRHS : (∫ w, U w ∂μ) = (N : ℝ) * μ.real E + r * (N : ℝ) := by
    have h1 : Integrable (fun w => (N : ℝ) * E.indicator (1 : Ω → ℝ) w) μ :=
      ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul (N : ℝ)
    have h2 : Integrable (fun _ : Ω => r * (N : ℝ)) μ := integrable_const _
    change (∫ w, ((N : ℝ) * E.indicator (1 : Ω → ℝ) w + r * (N : ℝ)) ∂μ) = _
    rw [integral_add h1 h2, integral_const_mul, integral_indicator_one hE_meas, integral_const]
    simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  nlinarith
