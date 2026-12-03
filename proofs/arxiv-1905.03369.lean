import OMAStatements.S_arxiv_1905_03369
import Mathlib

open OMA.S_arxiv_1905_03369

private abbrev P := ℝ × ℝ

private noncomputable def dir (f : P → ℝ) (v : P) (p : P) := fderiv ℝ f p v

private abbrev Smooth (f : P → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

private lemma ds {f : P → ℝ} (h : Smooth f) (v : P) : Smooth (dir f v) := by
  unfold dir Smooth
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

private lemma alongX {f : P → ℝ} (h : Smooth f) (x t : ℝ) : HasDerivAt (fun y => f (y,t)) (dir f (1,0) (x,t)) x := by
  exact ((h.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))

private lemma alongT {f : P → ℝ} (h : Smooth f) (x t : ℝ) : HasDerivAt (fun s => f (x,s)) (dir f (0,1) (x,t)) t := by
  exact ((h.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

private noncomputable def X (f : P → ℝ) : P → ℝ := dir f (1,0)

private lemma lineX {f : P → ℝ} (h : Smooth f) (t : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => f (x,t)) := by
  apply h.comp
  fun_prop

private lemma lineT {f : P → ℝ} (h : Smooth f) (x : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => f (x,t)) := by
  apply h.comp
  fun_prop

private lemma dx_dir {f : P → ℝ} (h : Smooth f) (x t : ℝ) :
    deriv (fun y => f (y,t)) x = dir f (1,0) (x,t) := by
  exact (((h.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv

private lemma dt_dir {f : P → ℝ} (h : Smooth f) (x t : ℝ) :
    deriv (fun s => f (x,s)) t = dir f (0,1) (x,t) := by
  exact (((h.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv

private noncomputable def Xn : ℕ → (P → ℝ) → P → ℝ
  | 0, f => f
  | n+1, f => X (Xn n f)

private lemma xnsmooth {f : P → ℝ} (h : Smooth f) : ∀ n, Smooth (Xn n f) := by
  intro n
  induction n with
  | zero => simpa [Xn] using h
  | succ n ih => simpa [Xn, X] using ds ih (1,0)

private lemma three {f g h k : ℝ → ℝ} (a : ∀ x, HasDerivAt f (g x) x) (b : ∀ x, HasDerivAt g (h x) x) (c : ∀ x, HasDerivAt h (k x) x) : iteratedDeriv 3 f = k := by
  have e1 : deriv f = g := funext fun x => (a x).deriv
  have e2 : deriv g = h := funext fun x => (b x).deriv
  have e3 : deriv h = k := funext fun x => (c x).deriv
  simp [iteratedDeriv_succ, iteratedDeriv_zero, e1, e2, e3]

private lemma ds2 {f : P → ℝ} (h : Smooth f) (v : P) : Smooth (dir f v) := by
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

private lemma alongX2 {f : P → ℝ} (h : Smooth f) (x t : ℝ) : HasDerivAt (fun y => f (y,t)) (dir f (1,0) (x,t)) x := by
  exact ((h.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))

private lemma alongT2 {f : P → ℝ} (h : Smooth f) (x t : ℝ) : HasDerivAt (fun s => f (x,s)) (dir f (0,1) (x,t)) t := by
  exact ((h.differentiable (by simp) (x,t)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

private lemma omaThree {f g h k : ℝ → ℝ} (a : ∀ x, HasDerivAt f (g x) x) (b : ∀ x, HasDerivAt g (h x) x) (c : ∀ x, HasDerivAt h (k x) x) : iteratedDeriv 3 f = k := by
  have e1 : deriv f = g := funext fun x => (a x).deriv
  have e2 : deriv g = h := funext fun x => (b x).deriv
  have e3 : deriv h = k := funext fun x => (c x).deriv
  simp [iteratedDeriv_succ, iteratedDeriv_zero, e1, e2, e3]

private lemma omaThree2 {f g h k : ℝ → ℝ}
    (a : ∀ x, HasDerivAt f (g x) x)
    (b : ∀ x, HasDerivAt g (h x) x)
    (c : ∀ x, HasDerivAt h (k x) x) : iteratedDeriv 3 f = k := by
  have e1 : deriv f = g := funext fun x => (a x).deriv
  have e2 : deriv g = h := funext fun x => (b x).deriv
  have e3 : deriv h = k := funext fun x => (c x).deriv
  simp [iteratedDeriv_succ, iteratedDeriv_zero, e1, e2, e3]

private abbrev P2 := ℝ × ℝ

private abbrev Smooth2 (f : P2 → ℝ) := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

private noncomputable def dir2 (f : P2 → ℝ) (v : P2) (p : P2) := fderiv ℝ f p v

private lemma commuting {f : P → ℝ} (h : Smooth f) (u v p : P) : dir (dir f u) v p = dir (dir f v) u p := by
  have h2 := h.contDiffAt.isSymmSndFDerivAt (x := p) (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) := h.fderiv_right (by simp)
  have hd := hh.differentiable (by simp) p
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const u), fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using h2 v u

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q h hm
  let F : P → ℝ := fun p => q p.1 p.2
  have hf : Smooth F := h
  let A := dir F (1,0)
  let B := dir A (1,0)
  let C := dir B (1,0)
  let D := dir C (1,0)
  let T := dir F (0,1)
  let E := dir T (1,0)
  have ha : Smooth A := ds hf _
  have hb : Smooth B := ds ha _
  have hc : Smooth C := ds hb _
  have ht : Smooth T := ds hf _
  have h0 (x t : ℝ) : HasDerivAt (fun y => q y t) (A (x,t)) x := alongX hf x t
  have h1 (x t : ℝ) : HasDerivAt (fun y => A (y,t)) (B (x,t)) x := alongX ha x t
  have h2 (x t : ℝ) : HasDerivAt (fun y => B (y,t)) (C (x,t)) x := alongX hb x t
  have h3 (x t : ℝ) : HasDerivAt (fun y => C (y,t)) (D (x,t)) x := alongX hc x t
  have hT (x t : ℝ) : HasDerivAt (q x) (T (x,t)) t := alongT hf x t
  have hE (x t : ℝ) : HasDerivAt (fun y => T (y,t)) (E (x,t)) x := alongX ht x t
  have hM (x t : ℝ) : HasDerivAt (fun s => A (x,s)) (E (x,t)) t := by
    rw [show E (x,t) = dir A (0,1) (x,t) from (commuting hf _ _ _).symm]
    exact alongT ha x t
  have ex (x t : ℝ) : dx q x t = A (x,t) := (h0 x t).deriv
  have base (x t : ℝ) : T (x,t) - 6 * q x t ^ 2 * A (x,t) + C (x,t) = 0 := by
    have eq3 := three (fun y => h0 y t) (fun y => h1 y t) (fun y => h2 y t)
    simpa only [dt, dx, dxxx, (hT x t).deriv, (h0 x t).deriv, eq3] using hm x t
  have differentiated (x t : ℝ) : E (x,t) - (6 * (2 * q x t * A (x,t)) * A (x,t) + 6 * q x t ^ 2 * B (x,t)) + D (x,t) = 0 := by
    have s := ((hE x t).sub ((((h0 x t).pow 2).const_mul 6).mul (h1 x t))).add (h3 x t)
    have eq := s.deriv
    change deriv (fun y => T (y,t) - 6 * q y t ^ 2 * A (y,t) + C (y,t)) x = _ at eq
    simp only [base, deriv_const] at eq
    simpa [mul_assoc] using eq.symm
  have general (a : ℝ) (aa : a^2 = 1) : IsKdV (fun x t => q x t ^ 2 + a * A (x,t)) := by
    intro x t
    have u1 (y : ℝ) : HasDerivAt (fun z => q z t ^ 2 + a * A (z,t)) (2 * q y t * A (y,t) + a * B (y,t)) y := by
      convert (((h0 y t).pow 2).add ((h1 y t).const_mul a)) using 1 <;> first | rfl | (funext z; rfl) | norm_num
    have u2 (y : ℝ) : HasDerivAt (fun z => 2 * q z t * A (z,t) + a * B (z,t)) (2 * A (y,t) * A (y,t) + 2 * q y t * B (y,t) + a * C (y,t)) y := by
      exact (((h0 y t).const_mul 2).mul (h1 y t)).add ((h2 y t).const_mul a)
    have u3 (y : ℝ) : HasDerivAt (fun z => 2 * A (z,t) * A (z,t) + 2 * q z t * B (z,t) + a * C (z,t)) (6 * A (y,t) * B (y,t) + 2 * q y t * C (y,t) + a * D (y,t)) y := by
      convert ((((h1 y t).const_mul 2).mul (h1 y t)).add (((h0 y t).const_mul 2).mul (h2 y t))).add ((h3 y t).const_mul a) using 1 <;> first | rfl | (funext z; rfl) | ring
    have ut : HasDerivAt (fun s => q x s ^ 2 + a * A (x,s)) (2 * q x t * T (x,t) + a * E (x,t)) t := by
      convert (((hT x t).pow 2).add ((hM x t).const_mul a)) using 1 <;> first | rfl | (funext z; rfl) | norm_num
    simp only [dt, dx, dxxx, ut.deriv, (u1 x).deriv, three u1 u2 u3]
    linear_combination 2 * q x t * base x t + a * differentiated x t - 6 * A (x,t) * B (x,t) * aa
  constructor
  · simpa only [ex, neg_one_mul, ← sub_eq_add_neg] using general (-1) (by norm_num)
  · simpa only [ex, one_mul] using general 1 (by norm_num)
