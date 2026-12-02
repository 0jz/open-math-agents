import OMAStatements.S_mo_354185
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354185.main := by
  intro U V pair zeroDual f x₀ hz hmin
  have hconj0 : OMA.S_mo_354185.fenchelConjugate pair f zeroDual = ((-f x₀ : ℝ) : EReal) := by
    unfold OMA.S_mo_354185.fenchelConjugate
    apply le_antisymm
    · apply iSup_le
      intro x
      rw [hz x]
      exact EReal.coe_le_coe_iff.mpr (by linarith [hmin x])
    · refine le_trans ?_ (le_iSup _ x₀)
      rw [hz x₀]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  apply le_antisymm
  · refine le_trans (iInf_le _ x₀) ?_
    unfold OMA.S_mo_354185.fenchelBiconjugate
    apply iSup_le
    intro w
    have hb : (((pair x₀ w - f x₀ : ℝ)) : EReal) ≤ OMA.S_mo_354185.fenchelConjugate pair f w := by
      unfold OMA.S_mo_354185.fenchelConjugate
      exact le_iSup (fun x => (((pair x w - f x : ℝ)) : EReal)) x₀
    generalize OMA.S_mo_354185.fenchelConjugate pair f w = b at hb
    induction b using EReal.rec with
    | bot => exact absurd (le_bot_iff.mp hb) (EReal.coe_ne_bot _)
    | top => simp
    | coe r =>
      rw [← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (by have := EReal.coe_le_coe_iff.mp hb; linarith)
  · apply le_iInf
    intro x
    unfold OMA.S_mo_354185.fenchelBiconjugate
    refine le_trans ?_ (le_iSup _ zeroDual)
    rw [hconj0, hz x, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
