import OMAStatements.S_mo_428304
import Mathlib
open Polynomial OMA.S_mo_428304 Filter
open scoped Topology
private theorem kd (x y u : ℝ) (hu : |u| < 1) : HasDerivAt (K x y) (K x y u * (B x y).eval u / A.eval u) u := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hu
  have h : 1-u^2 ≠ 0 := by nlinarith
  have h' : 1+u ≠ 0 := by linarith
  have i := hasDerivAt_id' u
  have t := (hasDerivAt_const u (1:ℝ)).sub (i.pow 2)
  have d := (((((Real.hasDerivAt_log h).comp u t).const_mul (-(1/2 : ℝ))).add (((i.const_mul 2).mul_const x |>.mul_const y).div ((hasDerivAt_const u (1:ℝ)).add i) h')).sub (((i.pow 2).mul_const ((x-y)^2)).div t h)).exp
  convert d using 1
  · rfl
  · simp [K,A,B, Function.comp_def] <;> field_simp <;> ring
private theorem aux (x y : ℝ) (s : ℕ) : ∀ u : ℝ, |u| < 1 → iteratedDeriv s (K x y) u = K x y u * (P x y s).eval u / (A.eval u)^s := by
  induction s with
  | zero => simp [P]
  | succ n ih =>
    intro u hu
    obtain ⟨hl,hr⟩ := abs_lt.mp hu
    have h : A.eval u ≠ 0 := by simp [A]; nlinarith
    have e : iteratedDeriv n (K x y) =ᶠ[𝓝 u] fun z => K x y z * (P x y n).eval z / (A.eval z)^n := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with z hz
      exact ih z hz

    rw [iteratedDeriv_succ, e.deriv_eq]
    have d := ((kd x y u hu).mul ((P x y n).hasDerivAt u)).div ((A.hasDerivAt u).pow n) (pow_ne_zero _ h)
    rw [show deriv (fun z => K x y z * (P x y n).eval z / A.eval z ^ n) u = _ from d.deriv]
    simp only [P, eval_add, eval_mul, eval_sub, eval_C]
    cases n with
    | zero => simp <;> field_simp <;> ring
    | succ n => simp only [Pi.pow_apply, Pi.mul_apply, Nat.succ_sub_one, Nat.cast_succ, pow_succ]; field_simp; ring
theorem OMA.solution : type_of% @OMA.S_mo_428304.main := by
 intro x y s u hu
 rw [aux x y s u hu]
 ring
