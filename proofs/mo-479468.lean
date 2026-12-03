import OMAStatements.S_mo_479468
import Mathlib

open OMA.S_mo_479468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479468.main) := by
  intro h
  let a : ℝ → ℝ → ℝ := fun s t => (1 + s) * t
  have ht (s : ℝ) : T a s = fun _ => 1 + s := by
    funext t
    simpa [T, a] using ((hasDerivAt_id t).const_mul (1+s)).deriv
  have hv (t : ℝ) : V a 0 t = t := by
    simpa [V, a] using ((((hasDerivAt_id (0:ℝ)).const_add 1).mul_const t).deriv)
  have hf (t : ℝ) : flux a t = t := by
    simp only [flux, hv, ht]
    simpa using congrArg (fun x : ℝ => t * x) (((hasDerivAt_id (0:ℝ)).const_add 1).deriv)
  have he : energy a = fun s => (1+s)^2 / 2 := by
    funext s
    simp [energy, ht]
  have hd : deriv (energy a) = fun s => 1+s := by
    rw [he]
    funext s
    have d : HasDerivAt (fun x : ℝ => 1+x) 1 s := (hasDerivAt_id s).const_add 1
    have e := ((d.fun_pow 2).div_const 2).deriv
    rw [e]
    simp <;> ring
  have bad := h 1 a zero_lt_one (by dsimp [a]; fun_prop) (by intros; simp [ht])
  rw [hd, hf, hf] at bad
  have hd0 : deriv (fun s : ℝ => 1 + s) 0 = 1 := ((hasDerivAt_id (0:ℝ)).const_add 1).deriv
  rw [hd0] at bad
  norm_num at bad
