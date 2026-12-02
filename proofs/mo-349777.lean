import OMAStatements.S_mo_349777
import Mathlib

namespace OMA.W257

noncomputable def KK (n : ℕ) (p : (Fin 1 → ℂ) × (Fin 1 → ℂ)) : ℂ :=
  Complex.exp (-(n : ℂ) * p.1 0 * (starRingEnd ℂ) (p.2 0))

def XX : Set (Fin 1 → ℂ) := (fun z : Fin 1 → ℂ => z 0) ⁻¹' {c : ℂ | 1 < c.re}

theorem XX_open : IsOpen XX := by
  have h : IsOpen {c : ℂ | 1 < c.re} := isOpen_lt continuous_const Complex.continuous_re
  exact h.preimage (continuous_apply 0)

theorem XX_conn : IsConnected XX := by
  have hc : Convex ℝ XX :=
    (convex_halfSpace_re_gt 1).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine hc.isConnected ⟨fun _ => 2, ?_⟩
  simp [XX]

open OMA.S_mo_349777 in
theorem KK_herm (n : ℕ) : HermitianSesqui XX (KK n) := by
  refine ⟨fun w _ => ?_, fun z _ => ?_, fun z _ w _ => ?_⟩
  · have : Differentiable ℂ (fun z : Fin 1 → ℂ => KK n (z, w)) := by
      show Differentiable ℂ (fun z : Fin 1 → ℂ =>
        Complex.exp (-(n : ℂ) * z 0 * (starRingEnd ℂ) (w 0)))
      fun_prop
    exact this.differentiableOn
  · have he : (fun w : Fin 1 → ℂ => (starRingEnd ℂ) (KK n (z, w))) =
        fun w => Complex.exp (-(n : ℂ) * (starRingEnd ℂ) (z 0) * w 0) := by
      funext w
      simp [KK, ← Complex.exp_conj]
    rw [he]
    have : Differentiable ℂ (fun w : Fin 1 → ℂ =>
        Complex.exp (-(n : ℂ) * (starRingEnd ℂ) (z 0) * w 0)) := by
      fun_prop
    exact this.differentiableOn
  · simp only [KK, ← Complex.exp_conj]
    congr 1
    simp
    ring

open OMA.S_mo_349777 in
theorem zero_herm : HermitianSesqui XX (0 : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) → ℂ) := by
  refine ⟨fun w _ => ?_, fun z _ => ?_, fun z _ w _ => ?_⟩
  · simp
  · simp
  · simp

theorem KK_norm (n : ℕ) (z w : Fin 1 → ℂ) :
    ‖KK n (z, w)‖ = Real.exp (-(n : ℝ) * (z 0 * (starRingEnd ℂ) (w 0)).re) := by
  unfold KK
  rw [Complex.norm_exp]
  congr 1
  rw [mul_assoc, show (-(n : ℂ)) = ((-(n : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

theorem diag (C : Set (Fin 1 → ℂ)) (hC : C ⊆ XX) :
    TendstoUniformlyOn (fun n z => KK n (z, z))
      (fun z => (0 : ((Fin 1 → ℂ) × (Fin 1 → ℂ)) → ℂ) (z, z)) Filter.atTop C := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h1 := (Metric.tendsto_nhds.mp ht) ε hε
  filter_upwards [h1] with n hn z hz
  have hz1 : 1 < (z 0).re := hC hz
  simp only [Pi.zero_apply, dist_zero_left, KK_norm]
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hn
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hn
  have hre : (z 0 * (starRingEnd ℂ) (z 0)).re = (z 0).re * (z 0).re + (z 0).im * (z 0).im := by
    simp [Complex.mul_re]
  rw [hre]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 1 ≤ (z 0).re * (z 0).re := by nlinarith
  nlinarith [mul_nonneg hn0 (sub_nonneg.mpr h2), mul_nonneg hn0 (mul_self_nonneg (z 0).im)]

end OMA.W257

open OMA.W257 in
theorem OMA.solution : type_of% @OMA.S_mo_349777.main := by
  intro h
  have key := h 1 XX XX_open XX_conn KK 0 KK_herm zero_herm
    (fun C _ hC => diag C hC)
    {((fun _ => (2 : ℂ) + 4 * Complex.I), (fun _ => (2 : ℂ) - 4 * Complex.I))}
    isCompact_singleton
    (by
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      constructor <;> simp [XX])
  have ht := key.tendsto_at (Set.mem_singleton _)
  have hn := (tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using ht))
  have hbig : ∀ n : ℕ, (1 : ℝ) ≤ ‖KK n ((fun _ => (2 : ℂ) + 4 * Complex.I),
      (fun _ => (2 : ℂ) - 4 * Complex.I))‖ := by
    intro n
    rw [KK_norm]
    have hre : (((2 : ℂ) + 4 * Complex.I) * (starRingEnd ℂ) ((2 : ℂ) - 4 * Complex.I)).re = -12 := by
      simp [Complex.mul_re]
      norm_num
    rw [hre]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have := ge_of_tendsto' hn hbig
  norm_num at this
