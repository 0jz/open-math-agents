import OMAStatements.S_arxiv_1905_03369
import Mathlib

namespace OMA.S_arxiv_1905_03369

lemma hasDerivAt_fst_aux {G : ℝ × ℝ → ℝ} (hG : Differentiable ℝ G) (x t : ℝ) :
    HasDerivAt (fun y => G (y, t)) (fderiv ℝ G (x, t) (1, 0)) x := by
  have h1 : HasDerivAt (fun y : ℝ => ((y, t) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact (hG (x, t)).hasFDerivAt.comp_hasDerivAt x h1

lemma hasDerivAt_snd_aux {G : ℝ × ℝ → ℝ} (hG : Differentiable ℝ G) (x t : ℝ) :
    HasDerivAt (fun s => G (x, s)) (fderiv ℝ G (x, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((x, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hG (x, t)).hasFDerivAt.comp_hasDerivAt t h1

lemma smooth_dir_aux {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (v : ℝ × ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => fderiv ℝ G p v) :=
  (hG.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

lemma smooth_diff_aux {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) :
    Differentiable ℝ G :=
  hG.differentiable (by simp)

lemma mixed_aux {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (p : ℝ × ℝ) :
    fderiv ℝ (fun p => fderiv ℝ F p (1, 0)) p (0, 1)
      = fderiv ℝ (fun p => fderiv ℝ F p (0, 1)) p (1, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiable (by simp)) p
  have key : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun p => fderiv ℝ F p v) p w = fderiv ℝ (fderiv ℝ F) p w v := by
    intro v w
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv
    rw [h]
    simp
  rw [key, key]
  have h2 : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  exact (hF.contDiffAt.isSymmSndFDerivAt h2).eq _ _

lemma iter3_aux (f : ℝ → ℝ) : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
    iteratedDeriv_succ, iteratedDeriv_one]

lemma core_aux (q : ℝ → ℝ → ℝ) (A B C D T Tx At : ℝ × ℝ → ℝ)
    (dF : ∀ x t, HasDerivAt (fun y => q y t) (A (x, t)) x)
    (dA : ∀ x t, HasDerivAt (fun y => A (y, t)) (B (x, t)) x)
    (dB : ∀ x t, HasDerivAt (fun y => B (y, t)) (C (x, t)) x)
    (dC : ∀ x t, HasDerivAt (fun y => C (y, t)) (D (x, t)) x)
    (tF : ∀ x t, HasDerivAt (fun s => q x s) (T (x, t)) t)
    (dT : ∀ x t, HasDerivAt (fun y => T (y, t)) (Tx (x, t)) x)
    (tA : ∀ x t, HasDerivAt (fun s => A (x, s)) (At (x, t)) t)
    (sym : ∀ p, At p = Tx p) (hm : IsMKdV q) (c : ℝ) (hc : c ^ 2 = 1) :
    IsKdV (fun x t => q x t ^ 2 + c * dx q x t) := by
  have dxq : dx q = fun x t => A (x, t) := by
    funext x t
    exact (dF x t).deriv
  have eA : ∀ t, deriv (fun y => q y t) = fun y => A (y, t) :=
    fun t => funext fun x => (dF x t).deriv
  have eB : ∀ t, deriv (fun y => A (y, t)) = fun y => B (y, t) :=
    fun t => funext fun x => (dA x t).deriv
  have h1 : ∀ x t, T (x, t) - 6 * q x t ^ 2 * A (x, t) + C (x, t) = 0 := by
    intro x t
    have h := hm x t
    have e1 : dt q x t = T (x, t) := (tF x t).deriv
    have e3 : dxxx q x t = C (x, t) := by
      unfold dxxx
      rw [iter3_aux, eA t, eB t]
      exact (dB x t).deriv
    rw [e1, dxq, e3] at h
    exact h
  have h2 : ∀ x t, Tx (x, t) - (6 * (2 * q x t * A (x, t)) * A (x, t) + 6 * q x t ^ 2 * B (x, t))
      + D (x, t) = 0 := by
    intro x t
    have h : HasDerivAt (fun y => T (y, t) - 6 * q y t ^ 2 * A (y, t) + C (y, t))
        (Tx (x, t) - (6 * (2 * q x t * A (x, t)) * A (x, t) + 6 * q x t ^ 2 * B (x, t))
          + D (x, t)) x :=
      (((dT x t).fun_sub ((((dF x t).fun_pow 2).const_mul 6).fun_mul (dA x t))).fun_add
        (dC x t)).congr_deriv (by ring)
    have h0 : (fun y => T (y, t) - 6 * q y t ^ 2 * A (y, t) + C (y, t)) = fun _ => (0 : ℝ) :=
      funext fun y => h1 y t
    rw [h0] at h
    exact h.unique (hasDerivAt_const x 0)
  rw [dxq]
  intro x t
  have ht : HasDerivAt (fun s => q x s ^ 2 + c * A (x, s))
      (2 * q x t * T (x, t) + c * At (x, t)) t :=
    (((tF x t).fun_pow 2).fun_add ((tA x t).const_mul c)).congr_deriv (by ring)
  have hx1 : ∀ y, HasDerivAt (fun y => q y t ^ 2 + c * A (y, t))
      (2 * q y t * A (y, t) + c * B (y, t)) y := fun y =>
    (((dF y t).fun_pow 2).fun_add ((dA y t).const_mul c)).congr_deriv (by ring)
  have hx2 : ∀ y, HasDerivAt (fun y => 2 * q y t * A (y, t) + c * B (y, t))
      (2 * A (y, t) * A (y, t) + 2 * q y t * B (y, t) + c * C (y, t)) y := fun y =>
    ((((dF y t).const_mul 2).fun_mul (dA y t)).fun_add ((dB y t).const_mul c)).congr_deriv
      (by ring)
  have hx3 : ∀ y, HasDerivAt
      (fun y => 2 * A (y, t) * A (y, t) + 2 * q y t * B (y, t) + c * C (y, t))
      (2 * B (y, t) * A (y, t) + 2 * A (y, t) * B (y, t)
        + (2 * A (y, t) * B (y, t) + 2 * q y t * C (y, t)) + c * D (y, t)) y := fun y =>
    (((((dA y t).const_mul 2).fun_mul (dA y t)).fun_add
      (((dF y t).const_mul 2).fun_mul (dB y t))).fun_add ((dC y t).const_mul c)).congr_deriv
      (by ring)
  have e1 : deriv (fun y => q y t ^ 2 + c * A (y, t))
      = fun y => 2 * q y t * A (y, t) + c * B (y, t) := funext fun y => (hx1 y).deriv
  have e2 : deriv (fun y => 2 * q y t * A (y, t) + c * B (y, t))
      = fun y => 2 * A (y, t) * A (y, t) + 2 * q y t * B (y, t) + c * C (y, t) :=
    funext fun y => (hx2 y).deriv
  have e_t : dt (fun x t => q x t ^ 2 + c * A (x, t)) x t
      = 2 * q x t * T (x, t) + c * At (x, t) := ht.deriv
  have e_x : dx (fun x t => q x t ^ 2 + c * A (x, t)) x t
      = 2 * q x t * A (x, t) + c * B (x, t) := (hx1 x).deriv
  have e_xxx : dxxx (fun x t => q x t ^ 2 + c * A (x, t)) x t
      = 2 * B (x, t) * A (x, t) + 2 * A (x, t) * B (x, t)
        + (2 * A (x, t) * B (x, t) + 2 * q x t * C (x, t)) + c * D (x, t) := by
    show iteratedDeriv 3 (fun y => q y t ^ 2 + c * A (y, t)) x = _
    rw [iter3_aux, e1, e2]
    exact (hx3 x).deriv
  rw [e_t, e_x, e_xxx]
  have hs := sym (x, t)
  have h1' := h1 x t
  have h2' := h2 x t
  linear_combination 2 * q x t * h1' + c * h2' + c * hs - 6 * A (x, t) * B (x, t) * hc

lemma key_aux (q : ℝ → ℝ → ℝ)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2)) (hm : IsMKdV q)
    (c : ℝ) (hc : c ^ 2 = 1) :
    IsKdV (fun x t => q x t ^ 2 + c * dx q x t) := by
  let A : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) p (1, 0)
  let B : ℝ × ℝ → ℝ := fun p => fderiv ℝ A p (1, 0)
  let C : ℝ × ℝ → ℝ := fun p => fderiv ℝ B p (1, 0)
  let T : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) p (0, 1)
  have hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A := smooth_dir_aux hq (1, 0)
  have hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B := smooth_dir_aux hA (1, 0)
  have hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C := smooth_dir_aux hB (1, 0)
  have hT : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T := smooth_dir_aux hq (0, 1)
  exact core_aux q A B C (fun p => fderiv ℝ C p (1, 0)) T (fun p => fderiv ℝ T p (1, 0))
    (fun p => fderiv ℝ A p (0, 1))
    (fun x t => hasDerivAt_fst_aux (smooth_diff_aux hq) x t)
    (fun x t => hasDerivAt_fst_aux (smooth_diff_aux hA) x t)
    (fun x t => hasDerivAt_fst_aux (smooth_diff_aux hB) x t)
    (fun x t => hasDerivAt_fst_aux (smooth_diff_aux hC) x t)
    (fun x t => hasDerivAt_snd_aux (smooth_diff_aux hq) x t)
    (fun x t => hasDerivAt_fst_aux (smooth_diff_aux hT) x t)
    (fun x t => hasDerivAt_snd_aux (smooth_diff_aux hA) x t)
    (fun p => mixed_aux hq p) hm c hc

end OMA.S_arxiv_1905_03369

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hm
  constructor
  · have e : (fun x t => q x t ^ 2 - OMA.S_arxiv_1905_03369.dx q x t)
        = (fun x t => q x t ^ 2 + (-1) * OMA.S_arxiv_1905_03369.dx q x t) := by
      funext x t
      ring
    rw [e]
    exact OMA.S_arxiv_1905_03369.key_aux q hq hm (-1) (by norm_num)
  · have e : (fun x t => q x t ^ 2 + OMA.S_arxiv_1905_03369.dx q x t)
        = (fun x t => q x t ^ 2 + 1 * OMA.S_arxiv_1905_03369.dx q x t) := by
      funext x t
      ring
    rw [e]
    exact OMA.S_arxiv_1905_03369.key_aux q hq hm 1 (by norm_num)
