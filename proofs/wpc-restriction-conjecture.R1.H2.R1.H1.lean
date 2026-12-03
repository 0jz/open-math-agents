import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1

open MeasureTheory
open scoped ENNReal

namespace OMA.RCH1

variable {n : ℕ}

noncomputable def σ (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val

noncomputable def Ex (g : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w ∂(σ n)

theorem Ex_smul (c : ℂ) (g : EuclideanSpace ℝ (Fin n) → ℂ) : Ex (c • g) = c • Ex g := by
  funext x
  simp only [Ex, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext w; ring

theorem Ex_zero (g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : g =ᵐ[σ n] 0) : Ex g = 0 := by
  funext x
  simp only [Ex, Pi.zero_apply]
  rw [integral_congr_ae (g := fun _ => (0 : ℂ))]
  · simp
  · filter_upwards [hg] with w hw
    rw [hw, Pi.zero_apply, mul_zero]

theorem bound (p : ℝ) (hp : 0 < p) (C : ℕ)
    (hC : ∀ g : EuclideanSpace ℝ (Fin n) → ℂ, AEStronglyMeasurable g (σ n) →
      (∀ᵐ w ∂(σ n), ‖g w‖ ≤ 1) → eLpNorm (Ex g) (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞))
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : MemLp g ⊤ (σ n)) :
    eLpNorm (Ex g) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm g ⊤ (σ n) := by
  obtain ⟨N, hN⟩ : ∃ N, eLpNorm g ⊤ (σ n) = N := ⟨_, rfl⟩
  have hNtop : N ≠ ⊤ := by rw [← hN]; exact hg.2.ne
  rw [hN, ENNReal.ofReal_natCast]
  rcases eq_or_ne N 0 with hN0 | hN0
  · have hg0 : g =ᵐ[σ n] 0 :=
      (eLpNorm_eq_zero_iff hg.1 ENNReal.top_ne_zero).mp (hN.trans hN0)
    rw [Ex_zero g hg0, eLpNorm_zero]
    exact zero_le
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((N.toReal)⁻¹ : ℝ) := ⟨_, rfl⟩
    have hcN : ‖c‖ₑ = N⁻¹ := by
      rw [hc, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hN0 hNtop), ENNReal.ofReal_toReal hNtop]
    have hle : ∀ᵐ w ∂(σ n), ‖(c • g) w‖ ≤ 1 := by
      have hae := enorm_ae_le_eLpNormEssSup g (σ n)
      rw [← eLpNorm_exponent_top, hN] at hae
      filter_upwards [hae] with w hw
      have h1 : ‖(c • g) w‖ₑ ≤ 1 := by
        rw [Pi.smul_apply, enorm_smul, hcN]
        calc N⁻¹ * ‖g w‖ₑ ≤ N⁻¹ * N := by gcongr
          _ = 1 := ENNReal.inv_mul_cancel hN0 hNtop
      rw [← ofReal_norm] at h1
      exact (ENNReal.ofReal_le_one).mp h1
    have h2 := hC (c • g) (hg.1.const_smul c) hle
    rw [Ex_smul, eLpNorm_const_smul, hcN] at h2
    calc eLpNorm (Ex g) (ENNReal.ofReal p) volume
        = N * (N⁻¹ * eLpNorm (Ex g) (ENNReal.ofReal p) volume) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hNtop, one_mul]
      _ ≤ N * (C : ℝ≥0∞) := by gcongr
      _ = (C : ℝ≥0∞) * N := mul_comm _ _

end OMA.RCH1

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1.H1 := by
  intro h n hn p hp
  obtain ⟨C, hC1, hC⟩ := h n hn p hp
  have hp0 : 0 < p := by
    have h1 : (0 : ℝ) < 2 * (n : ℝ) / (n - 1) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      apply div_pos <;> linarith
    linarith
  refine ⟨C, by exact_mod_cast hC1, fun g hg => ?_⟩
  exact OMA.RCH1.bound p hp0 C (fun g hm hb => hC g hm hb) g hg
