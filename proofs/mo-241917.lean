import OMAStatements.S_mo_241917
import Mathlib
open OMA.S_mo_241917
private theorem curve (u : Field) (hu : Differentiable ℝ u) (x t : ℝ) :
    HasDerivAt (along u x) (transport u (x+t) t) t := by
  have hp : HasDerivAt (fun z : ℝ => (x+z,z)) (1,1) t := by
    simpa using (((hasDerivAt_id t).const_add x).prodMk (hasDerivAt_id t))
  have h := (hu (x+t,t)).hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => (x+z,z)) t hp
  have e : ((1,1) : ℝ × ℝ) = (0,1)+(1,0) := by norm_num
  rw [e, map_add] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_241917.main := by
  intro S I L lam eta r s i l hS hI hL
  constructor
  · rintro ⟨h,b,d⟩
    refine ⟨?_, by simpa [along] using b, by simpa [along] using d, ?_⟩
    · intro x t hx ht
      obtain ⟨p,q,k⟩ := h (x+t) t hx ht
      exact ⟨p ▸ curve S hS x t, q ▸ curve I hI x t, k ▸ curve L hL x t⟩
    · intro x t hx ht
      dsimp only
      let b₁ := max 0 (-x)
      let N := if 0 ≤ x then s+i+l else 1
      let v := if 0 ≤ x then l else 0
      let w := fun z : ℝ => Real.exp ((eta+r)*z)
      let F := fun z => along S x z + along I x z + along L x z
      have hb : b₁ ≤ t := max_le ht (by linarith)
      have entry : F b₁ = N ∧ along L x b₁ = v := by
        by_cases hx' : 0 ≤ x
        · obtain ⟨p,q,k⟩ := d x hx'
          simp [F,b₁,N,v,hx',max_eq_left (neg_nonpos.mpr hx'),along,p,q,k]
        · have hn : 0 ≤ -x := by linarith
          obtain ⟨p,q,k⟩ := b (-x) hn
          simp [F,b₁,N,v,hx',max_eq_right hn,along,p,q,k]
      have total (z : ℝ) (hz : b₁ ≤ z) : F z = N := by
        have hd (y : ℝ) (hy : y ∈ Set.uIcc b₁ z) : HasDerivAt F 0 y := by
          rw [Set.uIcc_of_le hz] at hy
          have h0 := le_trans (le_max_left 0 (-x)) hy.1
          have h1 := le_trans (le_max_right 0 (-x)) hy.1
          obtain ⟨p,q,k⟩ := h (x+y) y (by linarith) h0
          have H := ((curve S hS x y).add (curve I hI x y)).add (curve L hL x y)
          rw [p,q,k] at H
          apply H.congr_deriv
          ring
        have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const (c := (0:ℝ)))
        simp at H
        linarith [entry.1]
      have hd (y : ℝ) (hy : y ∈ Set.uIcc b₁ t) : HasDerivAt (fun z => w z * along L x z) (w y*(eta*(N-along S x y))) y := by
        rw [Set.uIcc_of_le hb] at hy
        have h0 := le_trans (le_max_left 0 (-x)) hy.1
        have h1 := le_trans (le_max_right 0 (-x)) hy.1
        have k := (h (x+y) y (by linarith) h0).2.2
        have H := (((hasDerivAt_id y).const_mul (eta+r)).exp).mul (curve L hL x y)
        rw [k] at H
        have e := total y hy.1
        dsimp [F,along] at e
        apply H.congr_deriv
        change _ = Real.exp ((eta+r)*y)*(eta*(N-S (x+y,y)))
        rw [← e]
        simp [along]; ring
      have cs : Continuous (along S x) := continuous_iff_continuousAt.mpr fun y => (curve S hS x y).continuousAt
      have ci : Continuous (fun y => w y*(eta*(N-along S x y))) := by dsimp [w]; fun_prop
      have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ci.intervalIntegrable b₁ t)
      rw [entry.2] at H
      have ans : along L x t = (w b₁*v + ∫ z in b₁..t, w z*(eta*(N-along S x z))) / w t := by
        apply (eq_div_iff (Real.exp_ne_zero _)).2
        linarith only [H, mul_comm (w t) (along L x t)]
      refine ⟨ans, ?_⟩
      change along I x t = N - along S x t - _
      rw [← ans]
      have e := total t hb
      dsimp [F] at e
      linarith
  · rintro ⟨h,b,d,e⟩
    refine ⟨?_, by simpa [along] using b, by simpa [along] using d⟩
    intro a t ha ht
    obtain ⟨p,q,k⟩ := h (a-t) t (by simpa using ha) ht
    simpa [along] using And.intro ((curve S hS (a-t) t).unique p) (And.intro ((curve I hI (a-t) t).unique q) ((curve L hL (a-t) t).unique k))
