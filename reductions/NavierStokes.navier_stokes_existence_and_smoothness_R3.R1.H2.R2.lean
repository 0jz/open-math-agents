import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1
import Mathlib

/-!
# R^3 L-Infinity Velocity Bound via Leray Kinetic Energy and Lipschitz Interpolation

Reduces `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2` (uniform `L^∞`
velocity bound `‖v x t‖ ≤ M` for local smooth unit-viscosity Navier-Stokes solutions on
`ℝ³ × [0, T)`) to two canonical PDE a priori estimates on `ℝ³`:

- `H1` (Uniform `L^2` kinetic energy bound on `[0, T)`): `∫ x : ℝ³, ‖v x t‖ ^ 2 ≤ E₀`
  uniformly for `t ∈ [0, T)` (the Leray-Hopf energy inequality).
- `H2` (Uniform spatial-gradient / Lipschitz bound on `[0, T)`): `‖fderiv ℝ (v · t) x‖ ≤ M₁`
  uniformly on `ℝ³ × [0, T)`.

In `main`, we prove the 3D `L^2 ∩ W^{1,∞} ↪ L^∞` interpolation inequality: on the shifted
unit cube `Q_x = x + [0, 1]^3` (volume `1`, diameter `√3 ≤ 2`), the mean value theorem
`Convex.norm_image_sub_le_of_norm_fderiv_le` yields `‖v x t‖ - 2 * M₁ ≤ ‖v y t‖` for all
`y ∈ Q_x`. Squaring and integrating over `Q_x ⊆ ℝ³` gives
`(‖v x t‖ - 2 * M₁)^2 ≤ ∫_{Q_x} ‖v y t‖^2 ≤ ∫_{ℝ³} ‖v y t‖^2 ≤ E₀`, hence
`‖v x t‖ ≤ 2 * max M₁ 0 + √(max E₀ 0)`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R2

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry NavierStokes
open scoped Laplacian

/-- The unit 3-cube `[0, 1]^3` in `ℝ³`. -/
def unitCube : Set ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)

private lemma volume_unitCube : volume unitCube = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) = unitCube := by
    ext x
    simp only [unitCube, Set.mem_preimage, Set.mem_image]
    constructor
    · intro hx
      exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [← hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp

private lemma isCompact_unitCube : IsCompact unitCube := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hc.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

private lemma norm_le_two_of_mem_unitCube {z : ℝ³} (hz : z ∈ unitCube) : ‖z‖ ≤ 2 := by
  obtain ⟨fz, hfz, rfl⟩ := hz
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_three]
  have hcoord : ∀ i : Fin 3, (fz i) ^ 2 ≤ 1 := by
    intro i
    have hi := hfz i (Set.mem_univ i)
    nlinarith [hi.1, hi.2]
  change ‖fz 0‖ ^ 2 + ‖fz 1‖ ^ 2 + ‖fz 2‖ ^ 2 ≤ 2 ^ 2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [hcoord 0, hcoord 1, hcoord 2]

/-- H1: Uniform `L^2` kinetic energy bound `∫ x : ℝ³, ‖v x t‖ ^ 2 ≤ E₀` on `[0, T)`
for local smooth unit-viscosity Navier-Stokes solutions on `ℝ³` (Leray-Hopf energy inequality). -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ E₀ : ℝ, ∀ t ∈ Ico 0 T, (∫ x : ℝ³, ‖v x t‖ ^ 2) ≤ E₀

/-- H2: Uniform spatial-gradient (Lipschitz) bound `‖fderiv ℝ (v · t) x‖ ≤ M₁` on
`ℝ³ × [0, T)` for local smooth unit-viscosity Navier-Stokes solutions on `ℝ³`. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ M₁ : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖fderiv ℝ (v · t) x‖ ≤ M₁

theorem main :
    H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨E₀, hE₀⟩ := h1 u₀ hu₀ T hT v p hsol
  obtain ⟨M₁, hM₁⟩ := h2 u₀ hu₀ T hT v p hsol
  set E₀' : ℝ := max E₀ 0
  set M₁' : ℝ := max M₁ 0
  have hE₀'_nonneg : 0 ≤ E₀' := le_max_right E₀ 0
  have hM₁'_nonneg : 0 ≤ M₁' := le_max_right M₁ 0
  refine ⟨2 * M₁' + Real.sqrt E₀', fun x t ht => ?_⟩
  by_cases hsmall : ‖v x t‖ ≤ 2 * M₁'
  · linarith [Real.sqrt_nonneg E₀']
  · replace hsmall : 2 * M₁' < ‖v x t‖ := lt_of_not_ge hsmall
    have hv_smooth_t : ContDiff ℝ ∞ (v · t) := by
      have h1' : ContDiffOn ℝ ∞ (fun y : ℝ³ => (↿v) (y, t)) univ :=
        hsol.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun y _ => Set.mk_mem_prod (Set.mem_univ _) ht)
      exact contDiffOn_univ.mp h1'
    have hv_diff : Differentiable ℝ (v · t) := hv_smooth_t.differentiable (by simp)
    have hv_cont : Continuous (v · t) := hv_smooth_t.continuous
    obtain ⟨C, hC⟩ := hsol.2.2.2.2.2 0 t ht.2
    have heLp : eLpNorm (v · t) 2 volume < ⊤ := by
      have hle : eLpNorm (iteratedFDeriv ℝ 0 (v · t)) 2 volume ≤ ENNReal.ofReal C :=
        hC t ⟨ht.1, le_rfl⟩
      have heq : eLpNorm (v · t) 2 volume = eLpNorm (iteratedFDeriv ℝ 0 (v · t)) 2 volume := by
        refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun y => ?_)
        simp [norm_iteratedFDeriv_zero]
      rw [heq]
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hmem : MemLp (v · t) 2 volume := ⟨hv_cont.aestronglyMeasurable, heLp⟩
    have hint_sq : Integrable (fun y : ℝ³ => ‖v y t‖ ^ 2) volume := hmem.norm.integrable_sq
    set Q : Set ℝ³ := (fun z : ℝ³ => x + z) '' unitCube
    have hQ_compact : IsCompact Q := isCompact_unitCube.image (continuous_const.add continuous_id)
    have hQ_vol : volume Q = 1 := by
      have hpre : (fun y : ℝ³ => y + (-x)) ⁻¹' unitCube = Q := by
        ext y
        simp only [Q, Set.mem_preimage, Set.mem_image]
        constructor
        · intro hy
          exact ⟨y + (-x), hy, by abel⟩
        · rintro ⟨z, hz, rfl⟩
          simpa [add_comm, add_left_comm, add_assoc] using hz
      rw [← hpre, measure_preimage_add_right volume (-x) unitCube, volume_unitCube]
    set a : ℝ := ‖v x t‖ - 2 * M₁'
    have ha_pos : 0 < a := sub_pos.mpr hsmall
    have hpt : ∀ y ∈ Q, a ^ 2 ≤ ‖v y t‖ ^ 2 := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hlip : ‖v x t - v (x + z) t‖ ≤ M₁' * ‖x - (x + z)‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ => hv_diff w)
          (fun w _ => le_trans (hM₁ w t ht) (le_max_left M₁ 0))
          convex_univ (Set.mem_univ (x + z)) (Set.mem_univ x)
      have hdist : ‖x - (x + z)‖ ≤ 2 := by
        have hsub : x - (x + z) = -z := by abel
        rw [hsub, norm_neg]
        exact norm_le_two_of_mem_unitCube hz
      have hmul : M₁' * ‖x - (x + z)‖ ≤ 2 * M₁' := by
        have := mul_le_mul_of_nonneg_left hdist hM₁'_nonneg
        linarith
      have hrev : ‖v x t‖ - ‖v (x + z) t‖ ≤ ‖v x t - v (x + z) t‖ := norm_sub_norm_le _ _
      have ha_le : a ≤ ‖v (x + z) t‖ := by linarith
      nlinarith
    have hint_const : IntegrableOn (fun _ : ℝ³ => a ^ 2) Q volume :=
      integrableOn_const (by rw [hQ_vol]; exact ENNReal.one_ne_top)
    have h1_le : ∫ _ in Q, a ^ 2 ≤ ∫ y in Q, ‖v y t‖ ^ 2 :=
      setIntegral_mono_on hint_const hint_sq.integrableOn hQ_compact.measurableSet hpt
    have h2_le : ∫ y in Q, ‖v y t‖ ^ 2 ≤ ∫ y : ℝ³, ‖v y t‖ ^ 2 :=
      setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun y => sq_nonneg _)
    have hconst_val : ∫ _ in Q, a ^ 2 = a ^ 2 := by
      rw [setIntegral_const, Measure.real, hQ_vol]
      simp
    have ha_sq_le : a ^ 2 ≤ E₀' := by
      have hE := le_trans (hE₀ t ht) (le_max_left E₀ 0)
      linarith
    have ha_le_sqrt : a ≤ Real.sqrt E₀' := by
      have hsq : Real.sqrt (a ^ 2) ≤ Real.sqrt E₀' := Real.sqrt_le_sqrt ha_sq_le
      rwa [Real.sqrt_sq ha_pos.le] at hsq
    linarith

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R2
