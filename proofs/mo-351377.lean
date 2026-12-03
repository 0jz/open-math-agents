import OMAStatements.S_mo_351377
import Mathlib

open OMA

 theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  unfold OMA.S_mo_351377.IsCocycle
  constructor
  · intro hz z hzco k hk
    obtain ⟨w, hw, a, ha⟩ := hz z hzco
    have hwi : w 1 = 0 := by
      have t := hw 1 1
      simpa using t
    have := ha k
    simpa [hk, hwi] using this
  · intro hr z hzco
    classical
    choose s hs using hπ
    have hEq : ∀ x y : G, π x = π y → z x = z y := by
      intro x y hxy
      have hk : π (y⁻¹ * x) = 1 := by
        rw [map_mul, map_inv, hxy]
        simp
      have hzk := hr z hzco (y⁻¹ * x) hk
      have hfac : x = y * (y⁻¹ * x) := by group
      rw [hfac, hzco]
      simp [hzk]
    let w : H → M := fun h => z (s h)
    have hw : OMA.S_mo_351377.IsCocycle (MonoidHom.id H) w := by
      intro h h'
      have heq : π (s (h * h')) = π (s h * s h') := by
        simp [hs]
      have e := hEq (s (h * h')) (s h * s h') heq
      dsimp [w] at e ⊢
      rw [e, hzco]
      simp [hs]
    refine ⟨w, hw, 0, ?_⟩
    intro g
    have e := hEq g (s (π g)) (by simp [hs])
    dsimp [w]
    rw [e]
    simp
