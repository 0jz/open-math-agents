import OMAStatements.S_mo_491660
import Mathlib

open FirstOrder FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_491660.main := by
  refine ⟨?_, ?_⟩
  · let _ := Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
    let _ := Ring.compatibleRingOfRing (AlgebraicClosure (RatFunc ℚ))
    have hc := Field.ACF_isComplete (p := 0) (Or.inr rfl)
    have h1 := hc.eq_complete_theory (AlgebraicClosure ℚ)
    have h2 := hc.eq_complete_theory (AlgebraicClosure (RatFunc ℚ))
    show Language.ring.completeTheory _ = Language.ring.completeTheory _
    rw [← h1, ← h2]
  · refine ⟨fun e => ?_⟩
    have halg : _root_.IsAlgebraic ℚ (e.symm (algebraMap (RatFunc ℚ) _ RatFunc.X)) :=
      (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _
    obtain ⟨p, hp0, hp⟩ := halg
    have h2 : Polynomial.aeval (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ))
        RatFunc.X) p = 0 := by
      have := congrArg e hp
      rw [map_zero] at this
      rw [← this, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, RingEquiv.apply_symm_apply]
      congr 1
      simp [eq_ratCast]
    rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _
      (algebraMap (RatFunc ℚ) _).injective] at h2
    refine RatFunc.transcendental_X ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h2
    simp only [eq_ratCast] at h2
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, eq_ratCast] using h2
