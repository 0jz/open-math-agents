import OMAStatements.S_mo_328734
import Mathlib

namespace OMA.W272

open scoped ContDiff
open OMA.S_mo_328734

noncomputable def psi (y : ℝ) : ℝ := expNegInvGlue (Real.sin (Real.pi * y) ^ 2 - 1 / 2)

theorem psi_smooth : ContDiff ℝ ∞ psi := by
  unfold psi
  exact expNegInvGlue.contDiff.comp (by fun_prop)

noncomputable def T (c : ℕ → ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  psi p.2 * c ⌊p.2⌋₊ * p.1 ^ (⌊p.2⌋₊ - j)

theorem T_smooth (c : ℕ → ℝ) (j : ℕ) : ContDiff ℝ ∞ (T c j) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x0, y0⟩
  by_cases h : Real.sin (Real.pi * y0) ^ 2 < 1 / 2
  · have hU : IsOpen {p : ℝ × ℝ | Real.sin (Real.pi * p.2) ^ 2 < 1 / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    have : T c j =ᶠ[nhds (x0, y0)] fun _ => 0 := by
      filter_upwards [hU.mem_nhds (show (x0, y0) ∈ _ from h)] with p hp
      have hp' : Real.sin (Real.pi * p.2) ^ 2 < 1 / 2 := hp
      simp only [T, psi]
      rw [expNegInvGlue.zero_of_nonpos (by linarith)]
      ring
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have hne : y0 ≠ (⌊y0⌋ : ℝ) := by
      intro he
      apply h
      rw [he, mul_comm, Real.sin_int_mul_pi]; norm_num
    have h1 : (⌊y0⌋ : ℝ) < y0 := lt_of_le_of_ne (Int.floor_le y0) (Ne.symm hne)
    have h2 : y0 < ⌊y0⌋ + 1 := Int.lt_floor_add_one y0
    have hU : IsOpen {p : ℝ × ℝ | (⌊y0⌋ : ℝ) < p.2 ∧ p.2 < ⌊y0⌋ + 1} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
    have : T c j =ᶠ[nhds (x0, y0)]
        fun p => psi p.2 * c ⌊y0⌋.toNat * p.1 ^ (⌊y0⌋.toNat - j) := by
      filter_upwards [hU.mem_nhds (show (x0, y0) ∈ _ from ⟨h1, h2⟩)] with p hp
      have : ⌊p.2⌋ = ⌊y0⌋ := Int.floor_eq_iff.mpr ⟨hp.1.le, hp.2⟩
      simp only [T]
      rw [← Int.floor_toNat, this]
    refine ContDiffAt.congr_of_eventuallyEq ?_ this
    apply ContDiff.contDiffAt
    have := psi_smooth
    fun_prop

theorem lieD_T (c : ℕ → ℝ) (j : ℕ) :
    lieD (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ))) (T c j) =
      T (fun m => c m * ((m - j : ℕ) : ℝ)) (j + 1) := by
  funext p
  have hd : DifferentiableAt ℝ (T c j) p := (T_smooth c j).differentiable (by simp) p
  have hg : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h1 : HasDerivAt (fun t : ℝ => T c j (t, p.2)) (fderiv ℝ (T c j) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (l := T c j) (l' := fderiv ℝ (T c j) p) p.1
      (show HasFDerivAt (T c j) (fderiv ℝ (T c j) p) (p.1, p.2) from hd.hasFDerivAt) hg
  have h2 : HasDerivAt (fun t : ℝ => T c j (t, p.2))
      (psi p.2 * c ⌊p.2⌋₊ * (((⌊p.2⌋₊ - j : ℕ) : ℝ) * p.1 ^ (⌊p.2⌋₊ - j - 1))) p.1 := by
    simp only [T]
    exact ((hasDerivAt_pow _ p.1).const_mul _)
  have := h1.unique h2
  show fderiv ℝ (T c j) p (1, 0) = _
  rw [this]; simp only [T, Nat.sub_sub]; ring

noncomputable def cn : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun m => cn n m * ((m - n : ℕ) : ℝ)

theorem iter (n : ℕ) :
    (lieD (fun _ : ℝ × ℝ => ((1 : ℝ), (0 : ℝ))))^[n] (T (cn 0) 0) = T (cn n) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, lieD_T]; rfl

theorem cn_zero (n m : ℕ) (h : m < n) : cn n m = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    show cn n m * ((m - n : ℕ) : ℝ) = 0
    have : m - n = 0 := by omega
    rw [this]; simp

theorem cn_ne (n m : ℕ) (h : n ≤ m) : cn n m ≠ 0 := by
  induction n with
  | zero => show (1 : ℝ) ≠ 0; norm_num
  | succ n ih =>
    show cn n m * ((m - n : ℕ) : ℝ) ≠ 0
    refine mul_ne_zero (ih (by omega)) ?_
    have : m - n ≠ 0 := by omega
    exact_mod_cast this

end OMA.W272

open OMA.W272 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328734.main) := by
  intro h
  obtain ⟨k, hk⟩ := h (ℝ × ℝ) (fun _ => (1, 0)) (T (cn 0) 0) contDiff_const (T_smooth _ _) (by
    intro x
    refine ⟨⌊x.2⌋₊ + 1, ?_⟩
    rw [iter]
    simp [T, cn_zero (⌊x.2⌋₊ + 1) ⌊x.2⌋₊ (by omega)])
  have h1 := hk (1, (k : ℝ) + 1 / 2)
  rw [iter] at h1
  have hfl : ⌊(k : ℝ) + 1 / 2⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have hcos : Real.cos (Real.pi * ((k : ℝ) + 1 / 2)) = 0 := by
    rw [Real.cos_eq_zero_iff]
    exact ⟨k, by push_cast; ring⟩
  have hsin : Real.sin (Real.pi * ((k : ℝ) + 1 / 2)) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * ((k : ℝ) + 1 / 2))
    rw [hcos] at this; linarith
  have hpsi : psi ((k : ℝ) + 1 / 2) ≠ 0 := by
    unfold psi
    rw [hsin]
    exact (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  simp only [T, hfl, one_pow, mul_one] at h1
  exact mul_ne_zero hpsi (cn_ne k k le_rfl) h1
