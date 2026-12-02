import OMAStatements.S_mo_186191
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.cov_congr_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X X' Y Y' : Ω → ℝ}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    covariance X Y μ = covariance X' Y' μ := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  apply integral_congr_ae
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_186191.main := by
  intro Ω _ μ _ X Z s hs hZ
  classical
  let E : Ω → Ω → ℝ := fun a => Set.indicator {a} (fun _ => (1:ℝ))
  let c : ℕ → Ω → ℝ := fun i a => Z a * X i a
  let Wf : ℕ → Ω → ℝ := fun i ω => ∑ a ∈ s, c i a * E a ω
  have hE : ∀ a ∈ s, MemLp (E a) 2 μ := fun a ha =>
    memLp_indicator_const 2 (hs a ha) (1:ℝ) (Or.inr (measure_ne_top μ _))
  have hEc : ∀ i, ∀ a ∈ s, MemLp (fun ω => c i a * E a ω) 2 μ := fun i a ha =>
    (hE a ha).const_mul (c i a)
  have hW : ∀ i, MemLp (Wf i) 2 μ := fun i => memLp_finsetSum s (hEc i)
  have hae : ∀ i, (fun ω => Z ω * X i ω) =ᵐ[μ] Wf i := by
    intro i
    filter_upwards [hZ] with ω hω
    simp only [Wf, c, E, Set.indicator_apply, Set.mem_singleton_iff, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases h0 : Z ω = 0
    · simp [h0]
    · simp [hω h0]
  refine ⟨fun i => (hW i).ae_eq (hae i).symm, fun m => ?_⟩
  have hentry : ∀ i j : Fin m,
      covariance (fun ω => Z ω * X i.val ω) (fun ω => Z ω * X j.val ω) μ =
        ∑ a ∈ s, c i a * ∑ b ∈ s, c j b * covariance (E a) (E b) μ := by
    intro i j
    rw [OMA.cov_congr_aux (hae i) (hae j)]
    simp only [Wf]
    rw [covariance_fun_sum_fun_sum' (hEc i) (hEc j)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [covariance_const_mul_left, covariance_const_mul_right]
  have hmat : (Matrix.of fun i j : Fin m =>
      covariance (fun ω => Z ω * X i.val ω) (fun ω => Z ω * X j.val ω) μ) =
      (Matrix.of fun (i : Fin m) (a : s) => c i a) *
        (Matrix.of fun (a : s) (j : Fin m) => ∑ b ∈ s, c j b * covariance (E a) (E b) μ) := by
    ext i j
    rw [Matrix.of_apply, hentry, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    exact (Finset.sum_coe_sort s (fun a => c i a * ∑ b ∈ s, c j b * covariance (E a) (E b) μ)).symm
  rw [hmat]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_le_card_width _).trans ?_
  simp
