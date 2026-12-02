import OMAStatements.S_mo_508253
import Mathlib

namespace OMA.W244

open Set

noncomputable def rho (x : ℝ) : ℝ := x ^ 2 - x

noncomputable def ca (x : ℝ) : ℝ := x ^ 2 * (1 - x) / (6 * x ^ 2 - 6 * x + 2)

noncomputable def cb (x : ℝ) : ℝ := x * (1 - x) * (4 - 6 * x) / (6 * x ^ 2 - 6 * x + 2)

noncomputable def u1 (x : ℝ) : ℝ := x - x ^ 2

noncomputable def u2 (x : ℝ) : ℝ := x ^ 2 - x ^ 3

theorem den_pos (x : ℝ) : 0 < 6 * x ^ 2 - 6 * x + 2 := by nlinarith [sq_nonneg (2 * x - 1)]

theorem hS : {x : ℝ | rho x < 0} = Ioo 0 1 := by
  ext x
  show x ^ 2 - x < 0 ↔ 0 < x ∧ x < 1
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith

theorem holder_of_contDiff (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    OMA.S_mo_508253.Holder 1 (closure {x : ℝ | rho x < 0}) f := by
  have hc : IsCompact (closure {x : ℝ | rho x < 0}) := by
    rw [hS]
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_Ioo 0 1).closure
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (hf.locallyLipschitz.locallyLipschitzOn (s := closure {x : ℝ | rho x < 0}))
  refine ⟨K, K.2, ?_⟩
  intro x hx y hy
  have := hK.dist_le_mul x hx y hy
  rw [Real.rpow_one]
  rw [Real.dist_eq] at this
  exact this

theorem ca_cd : ContDiff ℝ 1 ca := by
  unfold ca
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun x => (den_pos x).ne')

theorem cb_cd : ContDiff ℝ 1 cb := by
  unfold cb
  exact ContDiff.div (by fun_prop) (by fun_prop) (fun x => (den_pos x).ne')

theorem pd_eq (u : ℝ → ℝ) (i : Unit) :
    OMA.S_mo_508253.pd (Module.Basis.singleton Unit ℝ) u i = deriv u := by
  funext x
  unfold OMA.S_mo_508253.pd
  rw [Module.Basis.singleton_apply]
  rfl

theorem op_eq (a b u : ℝ → ℝ) (x : ℝ) :
    OMA.S_mo_508253.op (Module.Basis.singleton Unit ℝ) (fun _ _ => a) (fun _ => b) u x
      = -(a x * deriv (deriv u) x) + b x * deriv u x := by
  unfold OMA.S_mo_508253.op
  simp only [pd_eq, Finset.univ_unique, Finset.sum_singleton]

theorem d1 : deriv u1 = fun x => 1 - 2 * x := by
  funext x
  have h := (hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)
  have h' : HasDerivAt u1 (1 - 2 * x) x := by
    exact h.congr_deriv (by norm_num)
  exact h'.deriv

theorem d1' (x : ℝ) : deriv (fun x : ℝ => 1 - 2 * x) x = -2 := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)
  have h' : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
    exact h.congr_deriv (by norm_num)
  exact h'.deriv

theorem d2 : deriv u2 = fun x => 2 * x - 3 * x ^ 2 := by
  funext x
  have h := (hasDerivAt_pow 2 x).sub (hasDerivAt_pow 3 x)
  have h' : HasDerivAt u2 (2 * x - 3 * x ^ 2) x := by
    exact h.congr_deriv (by norm_num)
  exact h'.deriv

theorem d2' (x : ℝ) : deriv (fun x : ℝ => 2 * x - 3 * x ^ 2) x = 2 - 6 * x := by
  have h := ((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 3)
  have h' : HasDerivAt (fun x : ℝ => 2 * x - 3 * x ^ 2) (2 - 6 * x) x := by
    exact h.congr_deriv (by norm_num; ring)
  exact h'.deriv

theorem pp1 : OMA.S_mo_508253.PositivePair {x : ℝ | rho x < 0}
    (OMA.S_mo_508253.op (Module.Basis.singleton Unit ℝ) (fun _ _ => ca) (fun _ => cb)) 2 u1 := by
  have hcd : ContDiff ℝ 2 u1 := by unfold u1; fun_prop
  refine ⟨hcd.contDiffOn, hcd.continuous.continuousOn, ?_, ?_⟩
  · rw [hS, frontier_Ioo (by norm_num)]
    rintro x (rfl | rfl) <;> simp [u1]
  · rw [hS]
    rintro x ⟨h0, h1⟩
    refine ⟨by unfold u1; nlinarith, ?_⟩
    rw [op_eq, d1, d1']
    have hd := (den_pos x).ne'
    have hca : ca x * (6 * x ^ 2 - 6 * x + 2) = x ^ 2 * (1 - x) := div_mul_cancel₀ _ hd
    have hcb : cb x * (6 * x ^ 2 - 6 * x + 2) = x * (1 - x) * (4 - 6 * x) := div_mul_cancel₀ _ hd
    apply mul_right_cancel₀ hd
    unfold u1
    linear_combination 2 * hca + (1 - 2 * x) * hcb

theorem pp2 : OMA.S_mo_508253.PositivePair {x : ℝ | rho x < 0}
    (OMA.S_mo_508253.op (Module.Basis.singleton Unit ℝ) (fun _ _ => ca) (fun _ => cb)) 3 u2 := by
  have hcd : ContDiff ℝ 2 u2 := by unfold u2; fun_prop
  refine ⟨hcd.contDiffOn, hcd.continuous.continuousOn, ?_, ?_⟩
  · rw [hS, frontier_Ioo (by norm_num)]
    rintro x (rfl | rfl) <;> simp [u2]
  · rw [hS]
    rintro x ⟨h0, h1⟩
    refine ⟨by unfold u2; nlinarith [mul_pos (pow_pos h0 2) (sub_pos.2 h1)], ?_⟩
    rw [op_eq, d2, d2']
    have hd := (den_pos x).ne'
    have hca : ca x * (6 * x ^ 2 - 6 * x + 2) = x ^ 2 * (1 - x) := div_mul_cancel₀ _ hd
    have hcb : cb x * (6 * x ^ 2 - 6 * x + 2) = x * (1 - x) * (4 - 6 * x) := div_mul_cancel₀ _ hd
    apply mul_right_cancel₀ hd
    unfold u2
    linear_combination (-(2 - 6 * x)) * hca + (2 * x - 3 * x ^ 2) * hcb

theorem reg (x : ℝ) (hx : rho x = 0) : fderiv ℝ rho x ≠ 0 := by
  intro h
  have h1 := (hasDerivAt_pow 2 x).sub (hasDerivAt_id' x)
  have h2 : deriv rho x = 2 * x - 1 := by
    have h' : HasDerivAt rho (2 * x - 1) x := by
      exact h1.congr_deriv (by norm_num)
    exact h'.deriv
  have h3 : deriv rho x = 0 := by
    rw [← fderiv_apply_one_eq_deriv, h]; rfl
  unfold rho at hx
  rw [h2] at h3
  nlinarith

end OMA.W244

open Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508253.main) := by
  intro h
  have key := h ℝ Unit (Module.Basis.singleton Unit ℝ) OMA.W244.rho
    (by unfold OMA.W244.rho; fun_prop) OMA.W244.reg
    (by
      show IsConnected {x : ℝ | OMA.W244.rho x < 0}
      rw [OMA.W244.hS]; exact isConnected_Ioo (by norm_num))
    (by
      show Bornology.IsBounded {x : ℝ | OMA.W244.rho x < 0}
      rw [OMA.W244.hS]; exact Metric.isBounded_Ioo 0 1)
    1 (fun _ _ => OMA.W244.ca) (fun _ => OMA.W244.cb) (by norm_num) le_rfl
    (fun _ _ => OMA.W244.holder_of_contDiff _ OMA.W244.ca_cd)
    (fun _ => OMA.W244.holder_of_contDiff _ OMA.W244.cb_cd)
    (fun _ _ _ _ => rfl)
    (by
      intro x hx ξ hξ
      have hx' : x ∈ {x : ℝ | OMA.W244.rho x < 0} := hx
      rw [OMA.W244.hS] at hx'
      simp only [Finset.univ_unique, Finset.sum_singleton]
      have h1 : ξ default ≠ 0 := by
        intro h0
        apply hξ
        funext i
        cases i
        exact h0
      have h2 : 0 < OMA.W244.ca x := by
        unfold OMA.W244.ca
        exact div_pos (mul_pos (pow_pos hx'.1 2) (sub_pos.2 hx'.2)) (OMA.W244.den_pos x)
      have h3 : 0 < ξ default * ξ default := mul_self_pos.2 h1
      nlinarith)
  obtain ⟨eig, u, _, huniq⟩ := key
  have e1 := (huniq 2 OMA.W244.u1 OMA.W244.pp1).1
  have e2 := (huniq 3 OMA.W244.u2 OMA.W244.pp2).1
  linarith
