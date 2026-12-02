import OMAStatements.S_arxiv_1905_03369
import Mathlib

/-!
The Miura transformation: if `q` is a smooth solution of the defocusing mKdV equation
`q_t - 6 q² q_x + q_xxx = 0`, then `q² - q_x` and `q² + q_x` solve KdV `u_t - 6 u u_x + u_xxx = 0`.

Both cases are `u = q² + ε q_x` with `ε² = 1` (`kdv_general`). Fix `(x, t)` and write `φ` for the
slice `y ↦ q y t`.
* `u_x = 2 φ φ' + ε φ''` and `u_xxx = 6 φ' φ'' + 2 φ φ''' + ε φ''''` (`derivs_u`).
* `q_t = 6 φ² φ' - φ'''` along the slice by mKdV, so `∂_x q_t = 12 φ φ'² + 6 φ² φ'' - φ''''`.
* `∂_t q_x = ∂_x q_t` by the symmetry of the second derivative of the joint function (`mixed`),
  the partial derivatives being values of the Fréchet derivative on `(1, 0)` and `(0, 1)`
  (`hasDerivAt_slice_fst`, `hasDerivAt_slice_snd`). Hence
  `u_t = 2 φ (6 φ² φ' - φ''') + ε (12 φ φ'² + 6 φ² φ'' - φ'''')`.
Then `u_t - 6 u u_x + u_xxx = 6 φ' φ'' (1 - ε²) = 0`.
-/

namespace AX190503369

open OMA.S_arxiv_1905_03369
open scoped ContDiff

theorem hasDerivAt_slice_fst (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g) (x t : ℝ) :
    HasDerivAt (fun y : ℝ => g (y, t)) (fderiv ℝ g (x, t) (1, 0)) x := by
  have hd : HasFDerivAt g (fderiv ℝ g (x, t)) (x, t) := (hg (x, t)).hasFDerivAt
  have h1 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hd.comp_hasDerivAt x h1

theorem hasDerivAt_slice_snd (g : ℝ × ℝ → ℝ) (hg : Differentiable ℝ g) (x t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x, s)) (fderiv ℝ g (x, t) (0, 1)) t := by
  have hd : HasFDerivAt g (fderiv ℝ g (x, t)) (x, t) := (hg (x, t)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hd.comp_hasDerivAt t h1

/-- Symmetry of the mixed second partial derivatives. -/
theorem mixed (Q : ℝ × ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q) (p : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ Q z (0, 1)) p (1, 0) =
      fderiv ℝ (fun z => fderiv ℝ Q z (1, 0)) p (0, 1) := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ Q) := hQ.fderiv_right (m := ∞) le_rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ Q) p := (hF.differentiable (by simp)).differentiableAt
  have e1 : fderiv ℝ (fun z => fderiv ℝ Q z (0, 1)) p =
      (fderiv ℝ (fderiv ℝ Q) p).flip (0, 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have e2 : fderiv ℝ (fun z => fderiv ℝ Q z (1, 0)) p =
      (fderiv ℝ (fderiv ℝ Q) p).flip (1, 0) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have hs : IsSymmSndFDerivAt ℝ Q p := hQ.contDiffAt.isSymmSndFDerivAt h2le
  rw [e1, e2, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact hs (1, 0) (0, 1)

theorem smooth_derivs (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∀ y, HasDerivAt φ (deriv φ y) y) ∧
    (∀ y, HasDerivAt (deriv φ) (deriv (deriv φ) y) y) ∧
    (∀ y, HasDerivAt (deriv (deriv φ)) (deriv (deriv (deriv φ)) y) y) ∧
    (∀ y, HasDerivAt (deriv (deriv (deriv φ))) (deriv (deriv (deriv (deriv φ))) y) y) := by
  have h1 := contDiff_infty_iff_deriv.mp hφ
  have h2 := contDiff_infty_iff_deriv.mp h1.2
  have h3 := contDiff_infty_iff_deriv.mp h2.2
  have h4 := contDiff_infty_iff_deriv.mp h3.2
  exact ⟨fun y => (h1.1 y).hasDerivAt, fun y => (h2.1 y).hasDerivAt,
    fun y => (h3.1 y).hasDerivAt, fun y => (h4.1 y).hasDerivAt⟩

/-- First and third derivative of `φ² + ε φ'`. -/
theorem derivs_u (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (ε : ℝ) (x : ℝ) :
    deriv (fun y => φ y ^ 2 + ε * deriv φ y) x = 2 * φ x * deriv φ x + ε * deriv (deriv φ) x ∧
    iteratedDeriv 3 (fun y => φ y ^ 2 + ε * deriv φ y) x =
      6 * deriv φ x * deriv (deriv φ) x + 2 * φ x * deriv (deriv (deriv φ)) x +
        ε * deriv (deriv (deriv (deriv φ))) x := by
  obtain ⟨h0, h1, h2, h3⟩ := smooth_derivs φ hφ
  have d1 : ∀ y, HasDerivAt (fun y => φ y ^ 2 + ε * deriv φ y)
      (2 * φ y * deriv φ y + ε * deriv (deriv φ) y) y := by
    intro y
    have h := ((h0 y).pow 2).add ((h1 y).const_mul ε)
    exact h.congr_deriv (by norm_num)
  have e1 : deriv (fun y => φ y ^ 2 + ε * deriv φ y) =
      fun y => 2 * φ y * deriv φ y + ε * deriv (deriv φ) y := funext fun y => (d1 y).deriv
  have d2 : ∀ y, HasDerivAt (fun y => 2 * φ y * deriv φ y + ε * deriv (deriv φ) y)
      (2 * (deriv φ y * deriv φ y + φ y * deriv (deriv φ) y) + ε * deriv (deriv (deriv φ)) y)
      y := by
    intro y
    have h := (((h0 y).const_mul 2).mul (h1 y)).add ((h2 y).const_mul ε)
    exact h.congr_deriv (by ring)
  have e2 : deriv (fun y => 2 * φ y * deriv φ y + ε * deriv (deriv φ) y) =
      fun y => 2 * (deriv φ y * deriv φ y + φ y * deriv (deriv φ) y) +
        ε * deriv (deriv (deriv φ)) y := funext fun y => (d2 y).deriv
  have d3 : ∀ y, HasDerivAt (fun y => 2 * (deriv φ y * deriv φ y + φ y * deriv (deriv φ) y) +
        ε * deriv (deriv (deriv φ)) y)
      (6 * deriv φ y * deriv (deriv φ) y + 2 * φ y * deriv (deriv (deriv φ)) y +
        ε * deriv (deriv (deriv (deriv φ))) y) y := by
    intro y
    have h := ((((h1 y).mul (h1 y)).add ((h0 y).mul (h2 y))).const_mul 2).add
      ((h3 y).const_mul ε)
    exact h.congr_deriv (by ring)
  refine ⟨(d1 x).deriv, ?_⟩
  rw [iteratedDeriv_eq_iterate]
  show deriv (deriv (deriv (fun y => φ y ^ 2 + ε * deriv φ y))) x = _
  rw [e1, e2]
  exact (d3 x).deriv

theorem kdv_general (q : ℝ → ℝ → ℝ)
    (hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (hm : IsMKdV q)
    (ε : ℝ) (hε : ε ^ 2 = 1) : IsKdV (fun x t => q x t ^ 2 + ε * dx q x t) := by
  intro x t
  have hQd : Differentiable ℝ (fun p : ℝ × ℝ => q p.1 p.2) := hq.differentiable (by simp)
  have hF : ContDiff ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2)) :=
    hq.fderiv_right (m := ∞) le_rfl
  have hQx : ContDiff ℝ ∞ (fun z => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) z (1, 0)) :=
    hF.clm_apply contDiff_const
  have hQt : ContDiff ℝ ∞ (fun z => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) z (0, 1)) :=
    hF.clm_apply contDiff_const
  have hdx : ∀ y s, dx q y s = fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (y, s) (1, 0) :=
    fun y s => (hasDerivAt_slice_fst _ hQd y s).deriv
  have hdt : ∀ y s, dt q y s = fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (y, s) (0, 1) :=
    fun y s => (hasDerivAt_slice_snd _ hQd y s).deriv
  have hφ : ContDiff ℝ ∞ (fun y => q y t) :=
    hq.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨h0, h1, h2, h3⟩ := smooth_derivs (fun y => q y t) hφ
  -- the mKdV equation along the slice `t`
  have hmk : ∀ y, fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (y, t) (0, 1) =
      6 * q y t ^ 2 * deriv (fun y => q y t) y -
        deriv (deriv (deriv (fun y => q y t))) y := by
    intro y
    have h := hm y t
    have h3' : dxxx q y t = deriv (deriv (deriv (fun y => q y t))) y := by
      unfold dxxx
      rw [iteratedDeriv_eq_iterate]
      rfl
    have h1' : dx q y t = deriv (fun y => q y t) y := rfl
    rw [hdt, h3', h1'] at h
    linarith
  have hB : HasDerivAt (fun y => 6 * q y t ^ 2 * deriv (fun y => q y t) y -
        deriv (deriv (deriv (fun y => q y t))) y)
      (12 * q x t * deriv (fun y => q y t) x ^ 2 +
        6 * q x t ^ 2 * deriv (deriv (fun y => q y t)) x -
        deriv (deriv (deriv (deriv (fun y => q y t)))) x) x := by
    have h := ((((h0 x).pow 2).const_mul 6).mul (h1 x)).sub (h3 x)
    exact h.congr_deriv (by norm_num; ring)
  have hmixed1 : fderiv ℝ (fun z => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) z (0, 1)) (x, t)
      (1, 0) = 12 * q x t * deriv (fun y => q y t) x ^ 2 +
        6 * q x t ^ 2 * deriv (deriv (fun y => q y t)) x -
        deriv (deriv (deriv (deriv (fun y => q y t)))) x := by
    rw [← (hasDerivAt_slice_fst _ (hQt.differentiable (by simp)) x t).deriv]
    have e : (fun y : ℝ => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (y, t) (0, 1)) =
        fun y => 6 * q y t ^ 2 * deriv (fun y => q y t) y -
          deriv (deriv (deriv (fun y => q y t))) y := funext hmk
    rw [e]
    exact hB.deriv
  -- time derivative of `q` and of `q_x`
  have ha : HasDerivAt (fun s => q x s)
      (6 * q x t ^ 2 * deriv (fun y => q y t) x - deriv (deriv (deriv (fun y => q y t))) x)
      t := by
    have h := hasDerivAt_slice_snd _ hQd x t
    rw [hmk x] at h
    exact h
  have hb : HasDerivAt (fun s => dx q x s)
      (12 * q x t * deriv (fun y => q y t) x ^ 2 +
        6 * q x t ^ 2 * deriv (deriv (fun y => q y t)) x -
        deriv (deriv (deriv (deriv (fun y => q y t)))) x) t := by
    have e : (fun s => dx q x s) =
        fun s => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, s) (1, 0) := funext fun s => hdx x s
    rw [e]
    have h := hasDerivAt_slice_snd _ (hQx.differentiable (by simp)) x t
    rw [← mixed _ hq (x, t), hmixed1] at h
    exact h
  have hdtu : dt (fun x t => q x t ^ 2 + ε * dx q x t) x t =
      2 * q x t * (6 * q x t ^ 2 * deriv (fun y => q y t) x -
        deriv (deriv (deriv (fun y => q y t))) x) +
      ε * (12 * q x t * deriv (fun y => q y t) x ^ 2 +
        6 * q x t ^ 2 * deriv (deriv (fun y => q y t)) x -
        deriv (deriv (deriv (deriv (fun y => q y t)))) x) := by
    show deriv (fun s => q x s ^ 2 + ε * dx q x s) t = _
    have h := (ha.pow 2).add (hb.const_mul ε)
    refine h.deriv.trans ?_
    norm_num
  obtain ⟨hdxu, hdxxxu⟩ := derivs_u (fun y => q y t) hφ ε x
  have hdxu' : dx (fun x t => q x t ^ 2 + ε * dx q x t) x t =
      2 * q x t * deriv (fun y => q y t) x + ε * deriv (deriv (fun y => q y t)) x := hdxu
  have hdxxxu' : dxxx (fun x t => q x t ^ 2 + ε * dx q x t) x t =
      6 * deriv (fun y => q y t) x * deriv (deriv (fun y => q y t)) x +
        2 * q x t * deriv (deriv (deriv (fun y => q y t))) x +
        ε * deriv (deriv (deriv (deriv (fun y => q y t)))) x := hdxxxu
  have hu : (fun x t => q x t ^ 2 + ε * dx q x t) x t =
      q x t ^ 2 + ε * deriv (fun y => q y t) x := rfl
  rw [hdtu, hdxu', hdxxxu', hu]
  linear_combination (-6 * deriv (fun y => q y t) x * deriv (deriv (fun y => q y t)) x) * hε

end AX190503369

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hm
  constructor
  · have h := AX190503369.kdv_general q hq hm (-1) (by norm_num)
    have e : (fun x t => q x t ^ 2 - OMA.S_arxiv_1905_03369.dx q x t) =
        (fun x t => q x t ^ 2 + (-1) * OMA.S_arxiv_1905_03369.dx q x t) := by
      funext x t
      ring
    rw [e]
    exact h
  · have h := AX190503369.kdv_general q hq hm 1 (by norm_num)
    have e : (fun x t => q x t ^ 2 + OMA.S_arxiv_1905_03369.dx q x t) =
        (fun x t => q x t ^ 2 + 1 * OMA.S_arxiv_1905_03369.dx q x t) := by
      funext x t
      ring
    rw [e]
    exact h
