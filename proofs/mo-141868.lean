import OMAStatements.S_mo_141868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hdv
    intro u pullback
    have hp : pullback = v := by
      funext t
      exact (push t).symm_apply_apply (v t)
    rw [hp]
    refine ⟨hv, ?_⟩
    have hd : deriv v = dv := funext fun t => (hv t).deriv
    rw [hd]
    exact hdv
  · intro X E _ _ D V u v du dv huv hD hu hv hc
    have key : ∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x := by
      intro t x
      have h1 : HasDerivAt (fun s => (s, D s x)) ((1 : ℝ), V t x) t :=
        (hasDerivAt_id t).prodMk (hD t x)
      have h2 : HasDerivAt (fun s => u (s, D s x)) (du t x (1, V t x)) t :=
        (hu t x).comp_hasDerivAt t h1
      have h3 : (fun s => u (s, D s x)) = fun s => v s x := funext fun s => huv s x
      rw [h3] at h2
      have h4 := h2.unique (hv t x)
      rw [← h4, ← map_add]
      simp
    refine ⟨key, fun x => ?_⟩
    have hk : (fun t => du t x (1, 0) + du t x (0, V t x)) = fun t => dv t x :=
      funext fun t => key t x
    rw [hk]
    exact hc x
  · intro d w hd0 hd hw
    intro D u
    refine ⟨fun x => by simp [D, hd0], fun t x => by simp [D, u], fun t x => ?_, fun t x => ?_,
      fun t x => ?_, ?_, ?_⟩
    · exact (hd t).const_add x
    · exact (hd t).const_sub x
    · exact (hasDerivAt_id x).sub_const (d t)
    · intro h
      apply hw
      have h' : Continuous (fun t => -(-w t)) := h.neg
      simp only [neg_neg] at h'
      exact h'
    · simp [continuous_const]
