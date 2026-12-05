import OMAStatements.S_mo_164284
import Mathlib

open Filter Topology MeasureTheory OMA.S_mo_164284

theorem aux164284_energy_nonneg (s : ℝ) (a : ℤ → ℂ) (k : ℤ) : 0 ≤ energy s a k := by
  unfold energy
  exact mul_nonneg (Real.rpow_nonneg (by positivity) s) (sq_nonneg _)

theorem aux164284_hasSum (s : ℝ) (a : ℤ → ℂ) (n : ℤ) :
    HasSum (energy s (fun k => a n * (Pi.single n (1 : ℂ) : ℤ → ℂ) k)) (energy s a n) := by
  have hfun : energy s (fun k => a n * (Pi.single n (1 : ℂ) : ℤ → ℂ) k) =
      fun k => if k = n then energy s a n else 0 := by
    funext k
    unfold energy
    by_cases h : k = n
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h, h]
  rw [hfun]
  exact hasSum_ite_eq n _

theorem OMA.solution : type_of% @OMA.S_mo_164284.main := by
  refine ⟨fun n x y => fourier (n : ℤ) x * fourier (-(n : ℤ)) y,
    fun n a k => a (n : ℤ) * (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [fourier_coe_apply]
    have hf : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hs : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => (z.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact ((contDiff_const.mul hf).div_const _).cexp.mul
      ((contDiff_const.mul hs).div_const _).cexp
  · intro n u
    funext k
    have h1 : kernelOp (fun x y => fourier (n : ℤ) x * fourier (-(n : ℤ)) y) u =
        fun x => fourierCoeff u (n : ℤ) * fourier (n : ℤ) x := by
      funext x
      unfold kernelOp fourierCoeff
      simp only [mul_assoc, smul_eq_mul]
      rw [integral_const_mul, mul_comm]
    show fourierCoeff (kernelOp (fun x y => fourier (n : ℤ) x * fourier (-(n : ℤ)) y) u) k =
      fourierCoeff u (n : ℤ) * (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k
    rw [h1, fourierCoeff.const_mul, fourierCoeff_fourier]
  · intro n s a ha
    have hsum := aux164284_hasSum s a (n : ℤ)
    refine ⟨hsum.summable, ?_⟩
    have e1 : normSq s (fun k => a (n : ℤ) * (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k) =
        energy s a (n : ℤ) := hsum.tsum_eq
    show normSq s (fun k => a (n : ℤ) * (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k) ≤ normSq s a
    rw [e1]
    exact Summable.le_tsum ha (n : ℤ) (fun k _ => aux164284_energy_nonneg s a k)
  · intro s a ha
    have e : (fun n : ℕ => normSq s (fun k => a (n : ℤ) * (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k)) =
        fun n : ℕ => energy s a (n : ℤ) := by
      funext n
      exact (aux164284_hasSum s a (n : ℤ)).tsum_eq
    show Tendsto (fun n : ℕ => normSq s (fun k => a (n : ℤ) * (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k))
      atTop (𝓝 0)
    rw [e]
    have h := Summable.tendsto_cofinite_zero ha
    have h2 := h.comp (Nat.cast_injective (R := ℤ)).tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h2
    exact h2
  · intro h
    have e : (fun n : ℕ => fourier (n : ℤ) (0 : Torus) * fourier (-(n : ℤ)) (0 : Torus)) =
        fun _ => (1 : ℂ) := by
      funext n
      rw [fourier_eval_zero, fourier_eval_zero, one_mul]
    have h' : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 0) := by
      rw [← e]
      exact h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
