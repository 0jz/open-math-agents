import OMAStatements.S_mo_179701
import Mathlib
open OMA.S_mo_179701 Real Complex
private noncomputable def e : OMA.S_mo_179701.Field ℝ := fun x y z => ![-Real.cos x * Real.sin y * Real.sin z, Real.sin x * Real.cos y * Real.sin z, 0]
private noncomputable def b : OMA.S_mo_179701.Field ℝ := fun x y z => ![-Real.sin x * Real.cos y * Real.cos z, -Real.cos x * Real.sin y * Real.cos z, 2 * Real.cos x * Real.cos y * Real.sin z]
private noncomputable def liftF (c : ℂ) (f : OMA.S_mo_179701.Field ℝ) : OMA.S_mo_179701.Field ℂ := fun x y z i => c * (f x y z i : ℂ)
private theorem derivLift (c : ℂ) (f : ℝ → ℝ) (t : ℝ) (h : DifferentiableAt ℝ f t) : deriv (fun u => c * (f u : ℂ)) t = c * ((deriv f t : ℝ) : ℂ) := by
 exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).const_mul c).deriv
private theorem smoothLift (c : ℂ) (f : (Fin 3 → ℝ) → ℝ) (h : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (fun p => c * (f p : ℂ)) := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)
private theorem realIntegral : (∫ z in 0..π, ∫ y in 0..π, ∫ x in y..π, (e x y z 1 * b x y z 2 - e x y z 2 * b x y z 1)) ≠ 0 := by
   have inner (y z : ℝ) : (∫ x in y..π, (e x y z 1 * b x y z 2 - e x y z 2 * b x y z 1)) = -(Real.sin y ^ 2 * Real.cos y ^ 2) * Real.sin z ^ 2 := by
     have hd (x : ℝ) : HasDerivAt (fun t : ℝ => Real.sin t * Real.sin t * Real.cos y ^ 2 * Real.sin z ^ 2)
         (e x y z 1 * b x y z 2 - e x y z 2 * b x y z 1) x := by
       convert ((((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)).mul_const (Real.cos y ^ 2)).mul_const (Real.sin z ^ 2)) using 1
       all_goals first | apply Subsingleton.elim | rfl | (simp [e, b] <;> ring)
     rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (by apply Continuous.intervalIntegrable; simp [e, b]; fun_prop)]
     simp only [Real.sin_pi, zero_mul]; ring
   simp_rw [inner, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
   have hp : 0 < ∫ y in 0..π, (Real.sin y ^ 2 * Real.cos y ^ 2) := by
     apply intervalIntegral.integral_pos Real.pi_pos (by fun_prop) (by intro x hx; positivity)
     refine ⟨π/4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
     rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; positivity
   have hq : 0 < ∫ z in 0..π, Real.sin z ^ 2 := by
     apply intervalIntegral.integral_pos Real.pi_pos (by fun_prop) (by intro x hx; positivity)
     exact ⟨π/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
   rw [intervalIntegral.integral_neg]
   exact mul_ne_zero (neg_ne_zero.mpr hp.ne') hq.ne'
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_179701.main := by
 let w : ℝ := √3
 let k : ℂ := -I / w
 have hw : 0 < w := by dsimp [w]; positivity
 have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
 have hs : (w : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
 have hk : I * w * k = 1 := by dsimp [k]; field_simp; simp
 have hk' : (3:ℂ) * k = -I * w := by rw [← hs]; dsimp [k]; field_simp
 refine ⟨w, liftF 1 e, liftF k b, hw, ?_, ?_, ?_, ?_⟩
 · intro i; fin_cases i <;> constructor <;> unfold liftF <;> apply smoothLift <;> simp [e,b] <;> fun_prop
 · intro x y z
   refine ⟨?_, ?_, ?_, ?_⟩ <;> try (ext1 i; fin_cases i)
   all_goals simp only [curl,divg,dx,dy,dz,liftF, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Pi.smul_apply,smul_eq_mul]
   all_goals simp (disch := (simp [e,b] <;> fun_prop)) only [derivLift]
   all_goals simp (disch := fun_prop) [e,b,deriv_fun_mul, neg_mul, mul_neg, Real.deriv_sin, Real.deriv_cos, ← mul_assoc, hk, ← hk'] <;> ring
 · intro x y z; simp [liftF,e,b,mul_comm,mul_left_comm]
 · intro h
   have hh := congrFun h 0
   have point (x y z : ℝ) : cross (liftF 1 e x y z) (fun j => star (liftF k b x y z j)) 0 = star k * ((e x y z 1 * b x y z 2 - e x y z 2 * b x y z 1 : ℝ) : ℂ) := by simp [cross,liftF]; ring
   simp only [momentum, point, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, Pi.zero_apply] at hh
   rcases mul_eq_zero.mp hh with hh | hh
   · have : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw'
     exact this (by simpa using hh)
   · exact realIntegral (by exact_mod_cast hh)
