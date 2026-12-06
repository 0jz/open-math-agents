import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1
import Mathlib

/-!
# Toroidal L-Infinity Velocity Bound via Spatial Momentum and Gradient Control

Reduces `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2` (uniform `L^∞`
velocity bound `‖v x t‖ ≤ M` for local smooth 1-periodic unit-viscosity Navier-Stokes solutions
on `[0, T)`) to two canonical PDE a priori estimates on the 3-torus `ℝ³/ℤ³`:

- `H1` (Uniform spatial momentum bound on `[0, T)`): the spatial average
  `∫ x in [0, 1]^3, v x t` remains uniformly bounded in norm on `[0, T)` (which holds by
  conservation of total momentum on the periodic torus).
- `H2` (Uniform spatial-gradient / Lipschitz bound on `[0, T)`): `‖fderiv ℝ (v · t) x‖ ≤ M₁`
  uniformly on `ℝ³ × [0, T)`.

In `main`, we prove the 3-torus Poincaré-Lipschitz `L^∞` inequality: using `ℤ³`-periodicity
to translate any `x ∈ ℝ³` into the unit cube `[0, 1]^3` (diameter `√3 ≤ 2`), applying the
mean value theorem `Convex.norm_image_sub_le_of_norm_fderiv_le` to bound
`‖v x₀ t - v y t‖ ≤ 2 * M₁` for `x₀, y ∈ [0, 1]^3`, and integrating over `y ∈ [0, 1]^3`
yields `‖v x t‖ ≤ M₀ + 2 * max M₁ 0`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1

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

private lemma isOnePeriodic_add_int_smul {f : ℝ³ → ℝ³} (hf : IsOnePeriodic f)
    (x : ℝ³) (i : Fin 3) (k : ℤ) :
    f (x + (k : ℝ) • EuclideanSpace.single i 1) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hsplit : x + (((n : ℤ) + 1 : ℤ) : ℝ) • EuclideanSpace.single i 1 =
        (x + (n : ℝ) • EuclideanSpace.single i 1) + EuclideanSpace.single i 1 := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [hsplit, hf _ i]
    simpa using ih
  | pred n ih =>
    set y : ℝ³ := x + (((-(n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single i 1)
    have hstep : y + EuclideanSpace.single i 1 =
        x + ((-(n : ℤ) : ℤ) : ℝ) • EuclideanSpace.single i 1 := by
      dsimp only [y]
      push_cast
      module
    rw [← hf y i, hstep, ih]

private lemma exists_mem_unitCube_eq {f : ℝ³ → ℝ³} (hf : IsOnePeriodic f) (x : ℝ³) :
    ∃ x₀ ∈ unitCube, f x = f x₀ := by
  let k : Fin 3 → ℤ := fun i => ⌊x.ofLp i⌋
  let x₀ : ℝ³ :=
    ((x + ((-(k 0) : ℤ) : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      ((-(k 1) : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      ((-(k 2) : ℤ) : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hfeq : f x₀ = f x := by
    dsimp only [x₀]
    rw [isOnePeriodic_add_int_smul hf _ 2 (-(k 2)),
      isOnePeriodic_add_int_smul hf _ 1 (-(k 1)),
      isOnePeriodic_add_int_smul hf x 0 (-(k 0))]
  have hmem : x₀ ∈ unitCube := by
    refine ⟨x₀.ofLp, ?_, rfl⟩
    intro i _
    have hcoord : x₀.ofLp i = x.ofLp i - (k i : ℝ) := by
      fin_cases i <;> simp [x₀, sub_eq_add_neg]
    rw [hcoord]
    refine ⟨sub_nonneg.mpr (Int.floor_le (x.ofLp i)), ?_⟩
    have hlt : x.ofLp i < (k i : ℝ) + 1 := Int.lt_floor_add_one (x.ofLp i)
    linarith
  exact ⟨x₀, hmem, hfeq.symm⟩

private lemma norm_sub_le_two_of_mem_unitCube {x y : ℝ³}
    (hx : x ∈ unitCube) (hy : y ∈ unitCube) : ‖x - y‖ ≤ 2 := by
  obtain ⟨fx, hfx, rfl⟩ := hx
  obtain ⟨fy, hfy, rfl⟩ := hy
  have hcoord : ∀ i : Fin 3, |fx i - fy i| ≤ 1 := by
    intro i
    have hx_i := hfx i (Set.mem_univ i)
    have hy_i := hfy i (Set.mem_univ i)
    rw [abs_le]
    constructor <;> linarith [hx_i.1, hx_i.2, hy_i.1, hy_i.2]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_three]
  have h0 : (fx 0 - fy 0) ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp (hcoord 0)]
  have h1 : (fx 1 - fy 1) ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp (hcoord 1)]
  have h2 : (fx 2 - fy 2) ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp (hcoord 2)]
  change ‖fx 0 - fy 0‖ ^ 2 + ‖fx 1 - fy 1‖ ^ 2 + ‖fx 2 - fy 2‖ ^ 2 ≤ 2 ^ 2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- H1: Uniform bound on the spatial momentum `∫ x in [0, 1]^3, v x t` over `t ∈ [0, T)`
for local smooth 1-periodic unit-viscosity Navier-Stokes solutions. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ M₀ : ℝ, ∀ t ∈ Ico 0 T, ‖∫ y in unitCube, v y t‖ ≤ M₀

/-- H2: Uniform spatial-gradient (Lipschitz) bound `‖fderiv ℝ (v · t) x‖ ≤ M₁` on
`ℝ³ × [0, T)` for local smooth 1-periodic unit-viscosity Navier-Stokes solutions. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ M₁ : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖fderiv ℝ (v · t) x‖ ≤ M₁

theorem main :
    H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨M₀, hM₀⟩ := h1 u₀ hu₀ T hT v p hsol
  obtain ⟨M₁, hM₁⟩ := h2 u₀ hu₀ T hT v p hsol
  set M₁' : ℝ := max M₁ 0
  have hM₁'_nonneg : 0 ≤ M₁' := le_max_right M₁ 0
  refine ⟨M₀ + 2 * M₁', fun x t ht => ?_⟩
  have hv_smooth_t : ContDiff ℝ ∞ (v · t) := by
    have h1' : ContDiffOn ℝ ∞ (fun y : ℝ³ => (↿v) (y, t)) univ :=
      hsol.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun y _ => Set.mk_mem_prod (Set.mem_univ _) ht)
    exact contDiffOn_univ.mp h1'
  have hv_diff : Differentiable ℝ (v · t) := hv_smooth_t.differentiable (by simp)
  have hv_cont : Continuous (v · t) := hv_smooth_t.continuous
  obtain ⟨x₀, hx₀, hx_eq⟩ := exists_mem_unitCube_eq (hsol.2.2.2.2.2.1 t ht) x
  rw [hx_eq]
  have hint_v : IntegrableOn (v · t) unitCube volume :=
    hv_cont.continuousOn.integrableOn_compact isCompact_unitCube
  have hint_c : IntegrableOn (fun _ : ℝ³ => v x₀ t) unitCube volume :=
    integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  have hsub_int : ∫ y in unitCube, (v x₀ t - v y t) = v x₀ t - ∫ y in unitCube, v y t := by
    rw [integral_sub hint_c hint_v, setIntegral_const, Measure.real, volume_unitCube]
    simp
  have hdiff_bound : ∀ y ∈ unitCube, ‖v x₀ t - v y t‖ ≤ 2 * M₁' := by
    intro y hy
    have hlip : ‖v x₀ t - v y t‖ ≤ M₁' * ‖x₀ - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hv_diff z)
        (fun z _ => le_trans (hM₁ z t ht) (le_max_left M₁ 0))
        convex_univ (Set.mem_univ y) (Set.mem_univ x₀)
    have hdist : ‖x₀ - y‖ ≤ 2 := norm_sub_le_two_of_mem_unitCube hx₀ hy
    have hmul : M₁' * ‖x₀ - y‖ ≤ M₁' * 2 := mul_le_mul_of_nonneg_left hdist hM₁'_nonneg
    linarith
  have hint_norm : ‖∫ y in unitCube, (v x₀ t - v y t)‖ ≤ 2 * M₁' := by
    have h1' : ‖∫ y in unitCube, (v x₀ t - v y t)‖ ≤ ∫ y in unitCube, ‖v x₀ t - v y t‖ :=
      norm_integral_le_integral_norm _
    have hint_const : IntegrableOn (fun _ : ℝ³ => 2 * M₁') unitCube volume :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    have h2' : ∫ y in unitCube, ‖v x₀ t - v y t‖ ≤ ∫ _ in unitCube, (2 * M₁' : ℝ) :=
      setIntegral_mono_on (hint_c.sub hint_v).norm hint_const isCompact_unitCube.measurableSet
        hdiff_bound
    have h3' : ∫ _ in unitCube, (2 * M₁' : ℝ) = 2 * M₁' := by
      rw [setIntegral_const, Measure.real, volume_unitCube]
      simp
    linarith
  have htri : ‖v x₀ t‖ ≤ ‖v x₀ t - ∫ y in unitCube, v y t‖ + ‖∫ y in unitCube, v y t‖ := by
    have hadd : v x₀ t = (v x₀ t - ∫ y in unitCube, v y t) + ∫ y in unitCube, v y t := by abel
    conv_lhs => rw [hadd]
    exact norm_add_le _ _
  rw [← hsub_int] at htri
  linarith [hM₀ t ht]

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1
