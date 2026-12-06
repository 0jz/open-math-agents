import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1
import Mathlib

/-!
# Periodic Local Well-Posedness and Blowup Dichotomy via Galilean Zero-Mean Reduction

Reduces `NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1` (the global
existence vs. finite-time `L^∞` blowup dichotomy for unit-viscosity periodic Navier-Stokes on
`ℝ³/ℤ³`) to the two classical pillars of local PDE theory restricted to non-trivial zero-mean
initial data (`spatialMean w₀ = 0` and `∃ x, w₀ x ≠ 0`):

- `H1` (Local-in-time existence): every non-zero, zero-mean smooth divergence-free 1-periodic
  initial velocity `w₀` admits a local smooth 1-periodic solution `(w, q)` on some `[0, T₀)`.
- `H2` (Maximal continuation / `L^∞` blowup alternative): any non-zero, zero-mean initial data
  admitting a local smooth solution either extends globally or develops a finite-time `L^∞`
  blowup on some `[0, T)`.

In `main`, we handle constant initial velocities `u₀ ≡ c` directly by constructing the global
steady solution `(v(x, t) = c, p(x, t) = 0)`, and for non-constant `u₀` we apply exact
Galilean boost invariance `v(x, t) = w(x - t • c, t) + c`, `p(x, t) = q(x - t • c, t)` (both
globally on `[0, ∞)` and locally on `[0, T)`), proving exact cancellation of the convective
and time-derivative drift terms and preserving `L^∞` blowup via `‖v(x + t • c, t)‖ ≥ ‖w(x, t)‖ - ‖c‖`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry NavierStokes Topology
open scoped Laplacian

/-- The unit 3-cube `[0, 1]^3` in `ℝ³`. -/
def unitCube : Set ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)

/-- The spatial average of a vector field over the unit 3-cube `[0, 1]^3`. -/
noncomputable def spatialMean (u : ℝ³ → ℝ³) : ℝ³ :=
  ∫ x in unitCube, u x

/-- A local smooth 1-periodic unit-viscosity Navier-Stokes solution on `[0, T)`. -/
def LocalPeriodicSolution (w₀ : ℝ³ → ℝ³) (T : ℝ)
    (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ∈ Ico 0 T,
    derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (w x t) =
      Δ (w · t) x - gradient (q · t) x) ∧
  (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (w · t) x = 0) ∧
  (∀ x, w x 0 = w₀ x) ∧
  ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T) ∧
  ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 T) ∧
  (∀ t ∈ Ico 0 T, IsOnePeriodic (w · t)) ∧
  (∀ t ∈ Ico 0 T, IsOnePeriodic (q · t))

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

private lemma spatialMean_sub_self {u : ℝ³ → ℝ³} (hu : Continuous u) :
    spatialMean (fun x => u x - spatialMean u) = 0 := by
  have hint : IntegrableOn u unitCube volume :=
    hu.continuousOn.integrableOn_compact isCompact_unitCube
  have hconst : IntegrableOn (fun _ : ℝ³ => spatialMean u) unitCube volume :=
    integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  change ∫ x in unitCube, (u x - spatialMean u) = 0
  rw [integral_sub hint hconst, setIntegral_const, Measure.real, volume_unitCube]
  simp [spatialMean]

private lemma initialPeriodic_sub_const {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionPeriodic u₀) (c : ℝ³) :
    InitialVelocityConditionPeriodic (fun x => u₀ x - c) where
  div_free x := by
    have hd : DifferentiableAt ℝ u₀ x := hu₀.smooth.differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun _ : ℝ³ => -c) x := differentiableAt_const _
    have heq : (fun y => u₀ y - c) = (fun y => u₀ y + (-c)) := by ext y; abel
    rw [heq, divergence_add hd h2, divergence_const, hu₀.div_free x, add_zero]
  smooth := hu₀.smooth.sub contDiff_const
  isOnePeriodic x i := by simp [hu₀.isOnePeriodic x i]

private lemma fderiv_comp_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ³ → F} {a x : ℝ³} (hg : DifferentiableAt ℝ g (x - a)) :
    fderiv ℝ (fun y => g (y - a)) x = fderiv ℝ g (x - a) := by
  have h1 : HasFDerivAt (fun y : ℝ³ => y - a) (ContinuousLinearMap.id ℝ ℝ³) x :=
    (hasFDerivAt_id x).sub_const a
  have h2 : HasFDerivAt g (fderiv ℝ g (x - a)) (x - a) := hg.hasFDerivAt
  have h3 : HasFDerivAt (fun y => g (y - a)) ((fderiv ℝ g (x - a)).comp (ContinuousLinearMap.id ℝ ℝ³)) x :=
    h2.comp x h1
  simpa using h3.fderiv

private lemma laplacian_comp_sub_const {g : ℝ³ → ℝ³} {a x : ℝ³} :
    Δ (fun y => g (y - a)) x = Δ g (x - a) := by
  have heq : (fun y => g (y - a)) = (fun y => g (y + (-a))) := by
    ext y; simp [sub_eq_add_neg]
  rw [heq]
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_comp_add_right]
  simp [sub_eq_add_neg]

private lemma derivWithin_Ico_eq_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T t : ℝ} (ht : t ∈ Ico 0 T) :
    derivWithin f (Ico 0 T) t = derivWithin f (Ici 0) t := by
  refine derivWithin_congr_set ?_
  filter_upwards [isOpen_Iio.mem_nhds ht.2] with s hs
  show (s ∈ Ico 0 T) = (s ∈ Ici 0)
  simp [Set.mem_Ico, Set.mem_Ici, show s < T from hs]

private lemma galilean_boost_global {u₀ : ℝ³ → ℝ³} (c : ℝ³)
    {w : ℝ³ → ℝ → ℝ³} {q : ℝ³ → ℝ → ℝ}
    (hw : NavierStokesExistenceAndSmoothnessPeriodic 1 (fun x => u₀ x - c) 0 w q) :
    NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0
      (fun x t => w (x - t • c) t + c)
      (fun x t => q (x - t • c) t) := by
  set v : ℝ³ → ℝ → ℝ³ := fun x t => w (x - t • c) t + c
  set p : ℝ³ → ℝ → ℝ := fun x t => q (x - t • c) t
  have hphi_smooth : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - z.2 • c, z.2)) :=
    (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
  have hphi_maps : MapsTo (fun z : ℝ³ × ℝ => (z.1 - z.2 • c, z.2))
      (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) :=
    fun ⟨_, _⟩ ⟨_, ht⟩ => Set.mk_mem_prod (Set.mem_univ _) ht
  have hw_space_smooth : ∀ s ≥ 0, ContDiff ℝ ∞ (w · s) := fun s hs =>
    contDiffOn_univ.mp <| hw.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ _ => Set.mk_mem_prod (Set.mem_univ _) hs)
  have hq_space_smooth : ∀ s ≥ 0, ContDiff ℝ ∞ (q · s) := fun s hs =>
    contDiffOn_univ.mp <| hw.pressure_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ _ => Set.mk_mem_prod (Set.mem_univ _) hs)
  have hderiv_v : ∀ x, ∀ t ≥ 0, fderiv ℝ (v · t) x = fderiv ℝ (w · t) (x - t • c) := fun x t ht => by
    have hwt : DifferentiableAt ℝ (w · t) (x - t • c) :=
      (hw_space_smooth t ht).differentiable (by simp) _
    rw [fderiv_add_const c, fderiv_comp_sub_const hwt]
  refine
    { navier_stokes := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial_condition := fun x => by simp [v, hw.initial_condition x]
      velocity_smooth := (hw.velocity_smooth.comp hphi_smooth.contDiffOn hphi_maps).add contDiffOn_const
      pressure_smooth := hw.pressure_smooth.comp hphi_smooth.contDiffOn hphi_maps
      isOnePeriodic_velocity := fun t ht x i => by
        simp only [v]
        have hadd : x + EuclideanSpace.single i 1 - t • c = (x - t • c) + EuclideanSpace.single i 1 := by abel
        have hper := hw.isOnePeriodic_velocity t ht (x - t • c) i
        dsimp only at hper
        rw [hadd, hper]
      isOnePeriodic_pressure := fun t ht x i => by
        simp only [p]
        have hadd : x + EuclideanSpace.single i 1 - t • c = (x - t • c) + EuclideanSpace.single i 1 := by abel
        have hper := hw.isOnePeriodic_pressure t ht (x - t • c) i
        dsimp only at hper
        rw [hadd, hper] }
  · set y : ℝ³ := x - t • c
    have hw_diff : DifferentiableWithinAt ℝ (↿w) (univ ×ˢ Ici 0) (y, t) :=
      (hw.velocity_smooth (y, t) (Set.mk_mem_prod (Set.mem_univ _) ht)).differentiableWithinAt (by simp)
    have hL_eval : ∀ z : ℝ³ × ℝ,
        fderivWithin ℝ (↿w) (univ ×ˢ Ici 0) (y, t) z =
          fderiv ℝ (w · t) y z.1 + z.2 • derivWithin (w y ·) (Ici 0) t := by
      intro z
      set L := fderivWithin ℝ (↿w) (univ ×ˢ Ici 0) (y, t)
      have hL : HasFDerivWithinAt (↿w) L (univ ×ˢ Ici 0) (y, t) := hw_diff.hasFDerivWithinAt
      have h1 : HasFDerivAt (fun x' : ℝ³ => (↿w) (x', t))
          (L.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) y := by
        have hinl : HasFDerivWithinAt (fun x' : ℝ³ => (x', t))
            (ContinuousLinearMap.inl ℝ ℝ³ ℝ) univ y :=
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)).hasFDerivWithinAt
        exact hasFDerivWithinAt_univ.mp (hL.comp y hinl (fun _ _ => Set.mk_mem_prod (Set.mem_univ _) ht))
      have h2 : HasDerivWithinAt (w y ·) (L (0, 1)) (Ici 0) t := by
        have hinr : HasDerivWithinAt (fun t' : ℝ => (y, t')) (0, (1 : ℝ)) (Ici 0) t :=
          (hasDerivWithinAt_const t (Ici 0) y).prodMk (hasDerivWithinAt_id t (Ici 0))
        exact hL.comp_hasDerivWithinAt t hinr (fun _ ht' => Set.mk_mem_prod (Set.mem_univ _) ht')
      have hz : z = (z.1, 0) + z.2 • ((0 : ℝ³), (1 : ℝ)) := by ext <;> simp
      calc
        L z = L ((z.1, 0) + z.2 • ((0 : ℝ³), (1 : ℝ))) := by rw [← hz]
        _ = L (z.1, 0) + z.2 • L (0, 1) := by rw [map_add, map_smul]
        _ = fderiv ℝ (w · t) y z.1 + z.2 • derivWithin (w y ·) (Ici 0) t := by
          have hfx : fderiv ℝ (w · t) y = L.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) := h1.fderiv
          rw [hfx, h2.derivWithin (uniqueDiffOn_Ici 0 t ht)]; rfl
    have hcurve : HasDerivWithinAt (fun t' : ℝ => (x - t' • c, t')) (-c, 1) (Ici 0) t := by
      have hsm : HasDerivWithinAt (fun t' : ℝ => t' • c) c (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).smul_const c
      simpa using ((hasDerivWithinAt_const t (Ici 0) x).sub hsm).prodMk (hasDerivWithinAt_id t (Ici 0))
    have hcomp_t : HasDerivWithinAt (fun t' : ℝ => w (x - t' • c) t')
        (fderivWithin ℝ (↿w) (univ ×ˢ Ici 0) (y, t) (-c, 1)) (Ici 0) t :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t' : ℝ => (x - t' • c, t')) t
        hw_diff.hasFDerivWithinAt hcurve
        (fun _ ht' => Set.mk_mem_prod (Set.mem_univ _) ht')
    have hv_t : HasDerivWithinAt (v x ·)
        (fderivWithin ℝ (↿w) (univ ×ˢ Ici 0) (y, t) (-c, 1)) (Ici 0) t :=
      hcomp_t.add_const c
    have hdt_v : derivWithin (v x ·) (Ici 0) t =
        derivWithin (w y ·) (Ici 0) t - fderiv ℝ (w · t) y c := by
      rw [hv_t.derivWithin (uniqueDiffOn_Ici 0 t ht), hL_eval (-c, 1)]
      simp only [map_neg, one_smul]
      abel
    have hconv_v : fderiv ℝ (v · t) x (v x t) =
        fderiv ℝ (w · t) y (w y t) + fderiv ℝ (w · t) y c := by
      rw [hderiv_v x t ht]
      simp [v, y, map_add]
    have hlap_v : Δ (v · t) x = Δ (w · t) y := by
      have hws : ContDiffAt ℝ 2 (fun z => w (z - t • c) t) x :=
        (((hw_space_smooth t ht).comp (contDiff_id.sub contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have h1 : Δ (v · t) x = Δ (fun z => w (z - t • c) t) x + Δ (fun _ : ℝ³ => c) x :=
        hws.laplacian_add contDiffAt_const
      rw [h1, InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero,
        laplacian_comp_sub_const (g := (w · t))]
    have hgrad_p : gradient (p · t) x = gradient (q · t) y := by
      have hqt : DifferentiableAt ℝ (q · t) y := (hq_space_smooth t ht).differentiable (by simp) y
      simp only [gradient, p]
      rw [fderiv_comp_sub_const hqt]
    have hpde_w := hw.navier_stokes y t ht
    simp only [Pi.zero_apply, add_zero, one_smul] at hpde_w ⊢
    rw [hdt_v, hconv_v, hlap_v, hgrad_p]
    have hcancel : (derivWithin (w y ·) (Ici 0) t - fderiv ℝ (w · t) y c) +
        (fderiv ℝ (w · t) y (w y t) + fderiv ℝ (w · t) y c) =
        derivWithin (w y ·) (Ici 0) t + fderiv ℝ (w · t) y (w y t) := by abel
    rw [hcancel, hpde_w]
  · simp only [divergence, hderiv_v x t ht]
    exact hw.div_free (x - t • c) t ht

private lemma galilean_boost_local {u₀ : ℝ³ → ℝ³} (c : ℝ³) {T : ℝ}
    {w : ℝ³ → ℝ → ℝ³} {q : ℝ³ → ℝ → ℝ}
    (hw : LocalPeriodicSolution (fun x => u₀ x - c) T w q) :
    LocalPeriodicSolution u₀ T
      (fun x t => w (x - t • c) t + c)
      (fun x t => q (x - t • c) t) := by
  obtain ⟨hpde, hdiv, hinit, hvs, hps, hperv, hperp⟩ := hw
  set v : ℝ³ → ℝ → ℝ³ := fun x t => w (x - t • c) t + c
  set p : ℝ³ → ℝ → ℝ := fun x t => q (x - t • c) t
  have hphi_smooth : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1 - z.2 • c, z.2)) :=
    (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
  have hphi_maps : MapsTo (fun z : ℝ³ × ℝ => (z.1 - z.2 • c, z.2))
      (univ ×ˢ Ico 0 T) (univ ×ˢ Ico 0 T) :=
    fun ⟨_, _⟩ ⟨_, ht⟩ => Set.mk_mem_prod (Set.mem_univ _) ht
  have hw_space_smooth : ∀ s ∈ Ico 0 T, ContDiff ℝ ∞ (w · s) := fun s hs =>
    contDiffOn_univ.mp <| hvs.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ _ => Set.mk_mem_prod (Set.mem_univ _) hs)
  have hq_space_smooth : ∀ s ∈ Ico 0 T, ContDiff ℝ ∞ (q · s) := fun s hs =>
    contDiffOn_univ.mp <| hps.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ _ => Set.mk_mem_prod (Set.mem_univ _) hs)
  have hderiv_v : ∀ x, ∀ t ∈ Ico 0 T, fderiv ℝ (v · t) x = fderiv ℝ (w · t) (x - t • c) := fun x t ht => by
    have hwt : DifferentiableAt ℝ (w · t) (x - t • c) :=
      (hw_space_smooth t ht).differentiable (by simp) _
    rw [fderiv_add_const c, fderiv_comp_sub_const hwt]
  refine ⟨fun x t ht => ?_, fun x t ht => ?_, fun x => by simp [v, hinit x],
    (hvs.comp hphi_smooth.contDiffOn hphi_maps).add contDiffOn_const,
    hps.comp hphi_smooth.contDiffOn hphi_maps, fun t ht x i => ?_, fun t ht x i => ?_⟩
  · set y : ℝ³ := x - t • c
    have hw_diff : DifferentiableWithinAt ℝ (↿w) (univ ×ˢ Ico 0 T) (y, t) :=
      (hvs (y, t) (Set.mk_mem_prod (Set.mem_univ _) ht)).differentiableWithinAt (by simp)
    have hL_eval : ∀ z : ℝ³ × ℝ,
        fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (y, t) z =
          fderiv ℝ (w · t) y z.1 + z.2 • derivWithin (w y ·) (Ico 0 T) t := by
      intro z
      set L := fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (y, t)
      have hL : HasFDerivWithinAt (↿w) L (univ ×ˢ Ico 0 T) (y, t) := hw_diff.hasFDerivWithinAt
      have h1 : HasFDerivAt (fun x' : ℝ³ => (↿w) (x', t))
          (L.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) y := by
        have hinl : HasFDerivWithinAt (fun x' : ℝ³ => (x', t))
            (ContinuousLinearMap.inl ℝ ℝ³ ℝ) univ y :=
          ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)).hasFDerivWithinAt
        exact hasFDerivWithinAt_univ.mp (hL.comp y hinl (fun _ _ => Set.mk_mem_prod (Set.mem_univ _) ht))
      have h2 : HasDerivWithinAt (w y ·) (L (0, 1)) (Ico 0 T) t := by
        have hinr : HasDerivWithinAt (fun t' : ℝ => (y, t')) (0, (1 : ℝ)) (Ico 0 T) t :=
          (hasDerivWithinAt_const t (Ico 0 T) y).prodMk (hasDerivWithinAt_id t (Ico 0 T))
        exact hL.comp_hasDerivWithinAt t hinr (fun _ ht' => Set.mk_mem_prod (Set.mem_univ _) ht')
      have hz : z = (z.1, 0) + z.2 • ((0 : ℝ³), (1 : ℝ)) := by ext <;> simp
      calc
        L z = L ((z.1, 0) + z.2 • ((0 : ℝ³), (1 : ℝ))) := by rw [← hz]
        _ = L (z.1, 0) + z.2 • L (0, 1) := by rw [map_add, map_smul]
        _ = fderiv ℝ (w · t) y z.1 + z.2 • derivWithin (w y ·) (Ico 0 T) t := by
          have hfx : fderiv ℝ (w · t) y = L.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) := h1.fderiv
          rw [hfx, h2.derivWithin (uniqueDiffOn_Ico (0 : ℝ) T t ht)]; rfl
    have hcurve : HasDerivWithinAt (fun t' : ℝ => (x - t' • c, t')) (-c, 1) (Ico 0 T) t := by
      have hsm : HasDerivWithinAt (fun t' : ℝ => t' • c) c (Ico 0 T) t := by
        simpa using (hasDerivWithinAt_id t (Ico 0 T)).smul_const c
      simpa using ((hasDerivWithinAt_const t (Ico 0 T) x).sub hsm).prodMk (hasDerivWithinAt_id t (Ico 0 T))
    have hcomp_t : HasDerivWithinAt (fun t' : ℝ => w (x - t' • c) t')
        (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (y, t) (-c, 1)) (Ico 0 T) t :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t' : ℝ => (x - t' • c, t')) t
        hw_diff.hasFDerivWithinAt hcurve
        (fun _ ht' => Set.mk_mem_prod (Set.mem_univ _) ht')
    have hv_t : HasDerivWithinAt (v x ·)
        (fderivWithin ℝ (↿w) (univ ×ˢ Ico 0 T) (y, t) (-c, 1)) (Ico 0 T) t :=
      hcomp_t.add_const c
    have hdt_v : derivWithin (v x ·) (Ici 0) t =
        derivWithin (w y ·) (Ici 0) t - fderiv ℝ (w · t) y c := by
      rw [← derivWithin_Ico_eq_Ici ht, hv_t.derivWithin (uniqueDiffOn_Ico (0 : ℝ) T t ht),
        hL_eval (-c, 1), derivWithin_Ico_eq_Ici ht]
      simp only [map_neg, one_smul]
      abel
    have hconv_v : fderiv ℝ (v · t) x (v x t) =
        fderiv ℝ (w · t) y (w y t) + fderiv ℝ (w · t) y c := by
      rw [hderiv_v x t ht]
      simp [v, y, map_add]
    have hlap_v : Δ (v · t) x = Δ (w · t) y := by
      have hws : ContDiffAt ℝ 2 (fun z => w (z - t • c) t) x :=
        (((hw_space_smooth t ht).comp (contDiff_id.sub contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have h1 : Δ (v · t) x = Δ (fun z => w (z - t • c) t) x + Δ (fun _ : ℝ³ => c) x :=
        hws.laplacian_add contDiffAt_const
      rw [h1, InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero,
        laplacian_comp_sub_const (g := (w · t))]
    have hgrad_p : gradient (p · t) x = gradient (q · t) y := by
      have hqt : DifferentiableAt ℝ (q · t) y := (hq_space_smooth t ht).differentiable (by simp) y
      simp only [gradient, p]
      rw [fderiv_comp_sub_const hqt]
    rw [hdt_v, hconv_v, hlap_v, hgrad_p]
    have hcancel : (derivWithin (w y ·) (Ici 0) t - fderiv ℝ (w · t) y c) +
        (fderiv ℝ (w · t) y (w y t) + fderiv ℝ (w · t) y c) =
        derivWithin (w y ·) (Ici 0) t + fderiv ℝ (w · t) y (w y t) := by abel
    rw [hcancel, hpde y t ht]
  · simp only [divergence, hderiv_v x t ht]
    exact hdiv (x - t • c) t ht
  · simp only [v]
    have hadd : x + EuclideanSpace.single i 1 - t • c = (x - t • c) + EuclideanSpace.single i 1 := by abel
    have hper := hperv t ht (x - t • c) i
    dsimp only at hper
    rw [hadd, hper]
  · simp only [p]
    have hadd : x + EuclideanSpace.single i 1 - t • c = (x - t • c) + EuclideanSpace.single i 1 := by abel
    have hper := hperp t ht (x - t • c) i
    dsimp only at hper
    rw [hadd, hper]

/-- H1: Local-in-time existence of smooth 1-periodic solutions for non-trivial zero-mean
initial velocity fields on `ℝ³/ℤ³`. -/
def H1 : Prop :=
  ∀ w₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic w₀ →
    spatialMean w₀ = 0 → (∃ x : ℝ³, w₀ x ≠ 0) →
    ∃ T > (0 : ℝ), ∃ (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ),
      LocalPeriodicSolution w₀ T w q

/-- H2: Maximal continuation / `L^∞` blowup alternative for non-trivial zero-mean periodic
initial data admitting a local smooth solution on `ℝ³/ℤ³`. -/
def H2 : Prop :=
  ∀ w₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic w₀ →
    spatialMean w₀ = 0 → (∃ x : ℝ³, w₀ x ≠ 0) →
    (∃ T₀ > (0 : ℝ), ∃ w₀s q₀s, LocalPeriodicSolution w₀ T₀ w₀s q₀s) →
    (∃ w q, NavierStokesExistenceAndSmoothnessPeriodic 1 w₀ 0 w q) ∨
    ∃ T > (0 : ℝ), ∃ (w : ℝ³ → ℝ → ℝ³) (q : ℝ³ → ℝ → ℝ),
      LocalPeriodicSolution w₀ T w q ∧
      ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖w x t‖

theorem main :
    H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H1 := by
  intro h1 h2 u₀ hu₀
  set c : ℝ³ := spatialMean u₀
  set w₀ : ℝ³ → ℝ³ := fun x => u₀ x - c
  have hw₀ : InitialVelocityConditionPeriodic w₀ := initialPeriodic_sub_const hu₀ c
  have hmean : spatialMean w₀ = 0 := spatialMean_sub_self hu₀.smooth.continuous
  by_cases hnz : ∃ x : ℝ³, w₀ x ≠ 0
  · have hloc_ex := h1 w₀ hw₀ hmean hnz
    rcases h2 w₀ hw₀ hmean hnz hloc_ex with ⟨w, q, hglob⟩ | ⟨T, hT, w, q, hloc, hblow⟩
    · exact Or.inl ⟨_, _, galilean_boost_global c hglob⟩
    · refine Or.inr ⟨T, hT, fun x t => w (x - t • c) t + c, fun x t => q (x - t • c) t,
        galilean_boost_local c hloc, fun M => ?_⟩
      obtain ⟨x, t, ht, hgt⟩ := hblow (M + ‖c‖)
      refine ⟨x + t • c, t, ht, ?_⟩
      have hsub : x + t • c - t • c = x := by abel
      dsimp only
      rw [hsub]
      have htri : ‖w x t‖ - ‖c‖ ≤ ‖w x t + c‖ := by
        have h := norm_add_le (w x t + c) (-c)
        simp only [add_neg_cancel_right, norm_neg] at h
        linarith
      linarith
  · have hu₀_const : ∀ x : ℝ³, u₀ x = c := fun x => by
      have h0 : w₀ x = 0 := by_contra fun hx => hnz ⟨x, hx⟩
      exact sub_eq_zero.mp h0
    left
    refine ⟨fun _ _ => c, fun _ _ => 0, {
      navier_stokes := fun x t ht => by
        have hd : derivWithin (fun _ : ℝ => c) (Ici 0) t = 0 :=
          (hasDerivWithinAt_const t (Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 t ht)
        simp [hd, InnerProductSpace.laplacian_const, gradient]
      div_free := fun x _ _ => divergence_const c x
      initial_condition := fun x => (hu₀_const x).symm
      velocity_smooth := contDiffOn_const
      pressure_smooth := contDiffOn_const
      isOnePeriodic_velocity := fun _ _ _ _ => rfl
      isOnePeriodic_pressure := fun _ _ _ _ => rfl
    }⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1
