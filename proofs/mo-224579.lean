import OMAStatements.S_mo_224579
import Mathlib

namespace OMA.W266

open OMA.S_mo_224579
open scoped ContDiff

abbrev V3 := Fin 3 → ℝ
def p : V3 := ![0, 0, 1]
def e1 : V3 := ![1, 0, 0]
def e2 : V3 := ![0, 1, 0]
noncomputable def c1 (t : ℝ) : V3 := ![Real.sin t, 0, Real.cos t]
noncomputable def c2 (t : ℝ) : V3 := ![0, Real.sin t, Real.cos t]
def X (x : V3) : V3 := ![-(x 0 * x 2), -(x 1 * x 2), 1 - x 2 ^ 2]
def Y (x : V3) : V3 := ![x 1, -(x 0), 0]

lemma c1_0 : c1 0 = p := by ext i; fin_cases i <;> simp [c1, p]
lemma c2_0 : c2 0 = p := by ext i; fin_cases i <;> simp [c2, p]

lemma c1_mem (t : ℝ) : c1 t ∈ sphere2 := by
  have := Real.sin_sq_add_cos_sq t
  simp only [sphere2, dot3, c1, Set.mem_setOf_eq]
  simp
  nlinarith
lemma c2_mem (t : ℝ) : c2 t ∈ sphere2 := by
  have := Real.sin_sq_add_cos_sq t
  simp only [sphere2, dot3, c2, Set.mem_setOf_eq]
  simp
  nlinarith

lemma hc1 : HasDerivAt c1 e1 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t => Real.sin t) 1 0
    simpa using Real.hasDerivAt_sin 0
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun t => Real.cos t) 0 0
    simpa using Real.hasDerivAt_cos 0

lemma hc2 : HasDerivAt c2 e2 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun t => Real.sin t) 1 0
    simpa using Real.hasDerivAt_sin 0
  · show HasDerivAt (fun t => Real.cos t) 0 0
    simpa using Real.hasDerivAt_cos 0

lemma hsc : HasDerivAt (fun t => -(Real.sin t * Real.cos t)) (-1) 0 := by
  have := ((Real.hasDerivAt_sin 0).fun_mul (Real.hasDerivAt_cos 0)).fun_neg
  simpa using this

lemma hcc : HasDerivAt (fun t => 1 - Real.cos t ^ 2) 0 0 := by
  have := ((Real.hasDerivAt_cos 0).fun_pow 2).const_sub 1
  simpa using this

lemma hns : HasDerivAt (fun t => -(Real.sin t)) (-1) 0 := by
  have := (Real.hasDerivAt_sin 0).fun_neg
  simpa using this

lemma hX1 : HasDerivAt (fun t => X (c1 t)) ![-1, 0, 0] 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hsc
  · show HasDerivAt (fun t : ℝ => -((0 : ℝ) * Real.cos t)) 0 0
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hcc

lemma hY1 : HasDerivAt (fun t => Y (c1 t)) ![0, -1, 0] 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · exact hns
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _

lemma hX2 : HasDerivAt (fun t => X (c2 t)) ![0, -1, 0] 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => -((0 : ℝ) * Real.cos t)) 0 0
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hsc
  · exact hcc

lemma hY2 : HasDerivAt (fun t => Y (c2 t)) ![1, 0, 0] 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t => Real.sin t) 1 0
    simpa using Real.hasDerivAt_sin 0
  · show HasDerivAt (fun _ : ℝ => -(0 : ℝ)) 0 0
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0
    exact hasDerivAt_const _ _

lemma curve_deriv (N ψ : V3 → V3) (c : ℝ → V3) (u w : V3) (hc : HasDerivAt c u 0)
    (hN : DifferentiableAt ℝ N (c 0)) (hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) (c 0))
    (hz : ∀ t, dot3 (N (c t)) (fderiv ℝ ψ (c t) w) = 0) :
    dot3 (fderiv ℝ N (c 0) u) (fderiv ℝ ψ (c 0) w) +
      dot3 (N (c 0)) (fderiv ℝ (fderiv ℝ ψ) (c 0) u w) = 0 := by
  have h1 : HasDerivAt (fun t => N (c t)) (fderiv ℝ N (c 0) u) 0 :=
    hN.hasFDerivAt.comp_hasDerivAt 0 hc
  have h2 : HasDerivAt (fun t => fderiv ℝ ψ (c t)) (fderiv ℝ (fderiv ℝ ψ) (c 0) u) 0 :=
    hψ2.hasFDerivAt.comp_hasDerivAt 0 hc
  have h3 : HasDerivAt (fun t => fderiv ℝ ψ (c t) w) (fderiv ℝ (fderiv ℝ ψ) (c 0) u w) 0 := by
    simpa using h2.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have k := (((hasDerivAt_pi.1 h1 0).mul (hasDerivAt_pi.1 h3 0)).add
    ((hasDerivAt_pi.1 h1 1).mul (hasDerivAt_pi.1 h3 1))).add
    ((hasDerivAt_pi.1 h1 2).mul (hasDerivAt_pi.1 h3 2))
  have k0 : HasDerivAt (fun t => N (c t) 0 * fderiv ℝ ψ (c t) w 0 +
      N (c t) 1 * fderiv ℝ ψ (c t) w 1 + N (c t) 2 * fderiv ℝ ψ (c t) w 2) 0 0 := by
    have : (fun t => N (c t) 0 * fderiv ℝ ψ (c t) w 0 +
      N (c t) 1 * fderiv ℝ ψ (c t) w 1 + N (c t) 2 * fderiv ℝ ψ (c t) w 2) = fun _ => 0 :=
      funext hz
    rw [this]; exact hasDerivAt_const _ _
  have := k.unique k0
  unfold dot3
  linarith

lemma curve_deriv2 (N ψ X Y : V3 → V3) (c : ℝ → V3) (u a b : V3) (hc : HasDerivAt c u 0)
    (hN2 : DifferentiableAt ℝ (fderiv ℝ N) (c 0)) (hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) (c 0))
    (hX : HasDerivAt (fun t => X (c t)) a 0) (hY : HasDerivAt (fun t => Y (c t)) b 0)
    (hX0 : X (c 0) = 0) (hY0 : Y (c 0) = 0)
    (hz : ∀ t, fderiv ℝ N (c t) (X (c t)) = fderiv ℝ ψ (c t) (Y (c t))) :
    fderiv ℝ N (c 0) a = fderiv ℝ ψ (c 0) b := by
  have h1 : HasDerivAt (fun t => fderiv ℝ N (c t)) (fderiv ℝ (fderiv ℝ N) (c 0) u) 0 :=
    hN2.hasFDerivAt.comp_hasDerivAt 0 hc
  have h2 : HasDerivAt (fun t => fderiv ℝ ψ (c t)) (fderiv ℝ (fderiv ℝ ψ) (c 0) u) 0 :=
    hψ2.hasFDerivAt.comp_hasDerivAt 0 hc
  have k1 := h1.clm_apply hX
  have k2 := h2.clm_apply hY
  have e : (fun t => fderiv ℝ N (c t) (X (c t))) = fun t => fderiv ℝ ψ (c t) (Y (c t)) :=
    funext hz
  rw [e] at k1
  have := k1.unique k2
  simpa [hX0, hY0] using this

lemma cX : ContDiff ℝ ∞ X := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ (fun x : V3 => -(x 0 * x 2)); fun_prop
  · show ContDiff ℝ ∞ (fun x : V3 => -(x 1 * x 2)); fun_prop
  · show ContDiff ℝ ∞ (fun x : V3 => 1 - x 2 ^ 2); fun_prop

lemma cY : ContDiff ℝ ∞ Y := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ (fun x : V3 => x 1); fun_prop
  · show ContDiff ℝ ∞ (fun x : V3 => -(x 0)); fun_prop
  · show ContDiff ℝ ∞ (fun _ : V3 => (0 : ℝ)); fun_prop

lemma tX : IsTangentToSphere X := by
  intro x hx
  have hx' : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := hx
  show x 0 * (-(x 0 * x 2)) + x 1 * (-(x 1 * x 2)) + x 2 * (1 - x 2 ^ 2) = 0
  linear_combination (-(x 2)) * hx'

lemma tY : IsTangentToSphere Y := by
  intro x hx
  show x 0 * (x 1) + x 1 * (-(x 0)) + x 2 * 0 = 0
  ring

lemma zXY : ∀ x ∈ sphere2, X x = 0 ↔ Y x = 0 := by
  intro x hx
  have hx' : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := hx
  constructor
  · intro h
    have h0 : -(x 0 * x 2) = 0 := congrFun h 0
    have h1 : -(x 1 * x 2) = 0 := congrFun h 1
    have h2 : 1 - x 2 ^ 2 = 0 := congrFun h 2
    have hx2 : x 2 ≠ 0 := by intro h'; rw [h'] at h2; norm_num at h2
    have a0 : x 0 = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp h0) with h' | h'
      · exact h'
      · exact (hx2 h').elim
    have a1 : x 1 = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp h1) with h' | h'
      · exact h'
      · exact (hx2 h').elim
    ext i; fin_cases i
    · exact a1
    · show -(x 0) = 0; rw [a0]; simp
    · rfl
  · intro h
    have a1 : x 1 = 0 := congrFun h 0
    have a0' : -(x 0) = 0 := congrFun h 1
    have a0 : x 0 = 0 := neg_eq_zero.mp a0'
    rw [a0, a1] at hx'
    ext i; fin_cases i
    · show -(x 0 * x 2) = 0; rw [a0]; simp
    · show -(x 1 * x 2) = 0; rw [a1]; simp
    · show 1 - x 2 ^ 2 = 0; nlinarith

lemma two_le : ((1 : WithTop ℕ∞) + 1 ≤ ∞) := by
  have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have e : (1 : WithTop ℕ∞) + 1 = ((2 : ℕ∞) : WithTop ℕ∞) := by norm_num
  rw [e]; exact this

lemma two_le2 : ((2 : WithTop ℕ∞) ≤ ∞) := by
  have h := two_le
  have e : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
  rw [e] at h; exact h

lemma key : ¬ ∃ (U : Set V3) (ψ N : V3 → V3),
    IsEmbeddedSphereWithNormal U ψ N ∧
      ∀ x ∈ sphere2, fderiv ℝ N x (X x) = fderiv ℝ ψ x (Y x) := by
  rintro ⟨U, ψ, N, hE, H⟩
  obtain ⟨hU, hsub, hψ, hN, _, himm, hunit, hnorm⟩ := hE
  have pS : p ∈ sphere2 := by rw [← c1_0]; exact c1_mem 0
  have pU := hsub pS
  have hψp : ContDiffAt ℝ ∞ ψ p := hψ.contDiffAt (hU.mem_nhds pU)
  have hNp : ContDiffAt ℝ ∞ N p := hN.contDiffAt (hU.mem_nhds pU)
  have dN : DifferentiableAt ℝ N p := hNp.differentiableAt (by simp)
  have dψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) p :=
    (hψp.fderiv_right (m := 1) two_le).differentiableAt one_ne_zero
  have dN2 : DifferentiableAt ℝ (fderiv ℝ N) p :=
    (hNp.fderiv_right (m := 1) two_le).differentiableAt one_ne_zero
  have sym : IsSymmSndFDerivAt ℝ ψ p := hψp.isSymmSndFDerivAt (by simp; exact two_le2)
  have Xp : X p = 0 := by ext i; fin_cases i <;> simp [X, p]
  have Yp : Y p = 0 := by ext i; fin_cases i <;> simp [Y, p]
  have E1 := curve_deriv N ψ c1 e1 e2 hc1 (by rw [c1_0]; exact dN) (by rw [c1_0]; exact dψ2)
    (fun t => hnorm (c1 t) (c1_mem t) e2 (by simp [dot3, c1, e2]))
  have E2 := curve_deriv N ψ c2 e2 e1 hc2 (by rw [c2_0]; exact dN) (by rw [c2_0]; exact dψ2)
    (fun t => hnorm (c2 t) (c2_mem t) e1 (by simp [dot3, c2, e1]))
  have F1 := curve_deriv2 N ψ X Y c1 e1 _ _ hc1 (by rw [c1_0]; exact dN2)
    (by rw [c1_0]; exact dψ2) hX1 hY1 (by rw [c1_0]; exact Xp) (by rw [c1_0]; exact Yp)
    (fun t => H (c1 t) (c1_mem t))
  have F2 := curve_deriv2 N ψ X Y c2 e2 _ _ hc2 (by rw [c2_0]; exact dN2)
    (by rw [c2_0]; exact dψ2) hX2 hY2 (by rw [c2_0]; exact Xp) (by rw [c2_0]; exact Yp)
    (fun t => H (c2 t) (c2_mem t))
  rw [c1_0] at E1 F1
  rw [c2_0] at E2 F2
  have n1 : (![-1, 0, 0] : V3) = -e1 := by ext i; fin_cases i <;> simp [e1]
  have n2 : (![0, -1, 0] : V3) = -e2 := by ext i; fin_cases i <;> simp [e2]
  have n3 : (![1, 0, 0] : V3) = e1 := rfl
  rw [n1, n2, map_neg, map_neg] at F1
  rw [n2, n3, map_neg] at F2
  have G1 : fderiv ℝ N p e1 = fderiv ℝ ψ p e2 := neg_injective F1
  have G2 : fderiv ℝ N p e2 = -(fderiv ℝ ψ p e1) := by rw [← F2]; simp
  have s := sym e1 e2
  rw [G1, s] at E1
  rw [G2] at E2
  unfold dot3 at E1 E2
  simp only [Pi.neg_apply] at E2
  have z0 : fderiv ℝ ψ p e1 0 = 0 := by
    nlinarith [sq_nonneg (fderiv ℝ ψ p e1 0), sq_nonneg (fderiv ℝ ψ p e1 1),
      sq_nonneg (fderiv ℝ ψ p e1 2), sq_nonneg (fderiv ℝ ψ p e2 0),
      sq_nonneg (fderiv ℝ ψ p e2 1), sq_nonneg (fderiv ℝ ψ p e2 2)]
  have z1 : fderiv ℝ ψ p e1 1 = 0 := by
    nlinarith [sq_nonneg (fderiv ℝ ψ p e1 0), sq_nonneg (fderiv ℝ ψ p e1 1),
      sq_nonneg (fderiv ℝ ψ p e1 2), sq_nonneg (fderiv ℝ ψ p e2 0),
      sq_nonneg (fderiv ℝ ψ p e2 1), sq_nonneg (fderiv ℝ ψ p e2 2)]
  have z2 : fderiv ℝ ψ p e1 2 = 0 := by
    nlinarith [sq_nonneg (fderiv ℝ ψ p e1 0), sq_nonneg (fderiv ℝ ψ p e1 1),
      sq_nonneg (fderiv ℝ ψ p e1 2), sq_nonneg (fderiv ℝ ψ p e2 0),
      sq_nonneg (fderiv ℝ ψ p e2 1), sq_nonneg (fderiv ℝ ψ p e2 2)]
  have z : fderiv ℝ ψ p e1 = 0 := by
    ext i; fin_cases i
    · exact z0
    · exact z1
    · exact z2
  have := himm p pS e1 (by simp [dot3, p, e1]) z
  have := congrFun this 0
  simp [e1] at this

end OMA.W266

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224579.main) := by
  intro h
  exact OMA.W266.key (h OMA.W266.X OMA.W266.Y OMA.W266.cX OMA.W266.cY OMA.W266.tX OMA.W266.tY
    OMA.W266.zXY)
