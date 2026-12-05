import OMAStatements.S_mo_273131
import Mathlib

open OMA.S_mo_273131 in
theorem OMA.solution : type_of% @OMA.S_mo_273131.main := by
  refine ⟨⟨fun _ => 1, differentiable_const _, fun z m n => by simp,
    fun h => by simpa using congrFun h 0⟩, ?_⟩
  refine ⟨fun m _ => (-1 : ℂ) ^ m, ?_, ?_, ?_⟩
  · intro m n p q
    exact zpow_add₀ (by norm_num) m p
  · refine ⟨fun z => Complex.exp (z.re * (Real.pi * Complex.I)), by fun_prop,
      fun z => Complex.exp_ne_zero _, ?_⟩
    intro z m n
    have h1 : (z + m + n * Complex.I).re = z.re + m := by simp
    show Complex.exp (((z + m + n * Complex.I).re : ℂ) * (Real.pi * Complex.I)) =
      (-1 : ℂ) ^ m * Complex.exp (z.re * (Real.pi * Complex.I))
    rw [h1]
    simp only [Complex.ofReal_add, Complex.ofReal_intCast]
    rw [add_mul, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_comm]
  · rintro ⟨f, hf, hE, hne⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    have hb : ∀ z, ‖f z‖ ≤ C := by
      intro z
      obtain ⟨w, hw⟩ : ∃ w : ℂ, w = z - (⌊z.re⌋ : ℂ) - (⌊z.im⌋ : ℂ) * Complex.I := ⟨_, rfl⟩
      have hz : z = w + (⌊z.re⌋ : ℂ) + (⌊z.im⌋ : ℂ) * Complex.I := by rw [hw]; ring
      have hre : w.re = z.re - ⌊z.re⌋ := by simp [hw]
      have him : w.im = z.im - ⌊z.im⌋ := by simp [hw]
      have hwmem : w ∈ Metric.closedBall (0 : ℂ) 2 := by
        rw [mem_closedBall_zero_iff]
        have h1 := Int.floor_le z.re
        have h2 := Int.lt_floor_add_one z.re
        have h3 := Int.floor_le z.im
        have h4 := Int.lt_floor_add_one z.im
        have hn := Complex.norm_le_abs_re_add_abs_im w
        have ha : |w.re| ≤ 1 := by rw [hre, abs_le]; constructor <;> linarith
        have hb' : |w.im| ≤ 1 := by rw [him, abs_le]; constructor <;> linarith
        linarith
      have h5 := hE w ⌊z.re⌋ ⌊z.im⌋
      rw [← hz] at h5
      rw [h5]
      simpa using hC w hwmem
    have hbdd : Bornology.IsBounded (Set.range f) := by
      rw [isBounded_iff_forall_norm_le]
      exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hb z⟩
    apply hne
    funext z
    have h2 := hf.apply_eq_apply_of_bounded hbdd (z + (1 : ℤ) + (0 : ℤ) * Complex.I) z
    have h3 : f z = -f z := by
      have h1 := hE z 1 0
      rw [h2] at h1
      simpa using h1
    show f z = 0
    linear_combination h3 / 2
