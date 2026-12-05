import OMAStatements.S_mo_338023
import Mathlib

def OMA.mm (a _b : Bool) (x y : ℂ) : ℂ := x + (bif a then (starRingEnd ℂ) y else y)
def OMA.ii (a : Bool) (x : ℂ) : ℂ := -(bif a then (starRingEnd ℂ) x else x)

theorem OMA.solution : type_of% @OMA.S_mo_338023.main := by
  refine ⟨OMA.mm, OMA.ii, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c x y z
    cases a <;> cases b <;> cases c <;> simp [OMA.mm] <;> ring
  · intro a x
    cases a <;> simp [OMA.mm, OMA.ii]
  · intro a b
    cases a
    · show ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.1 + p.2)
      exact contDiff_fst.add contDiff_snd
    · show ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.1 + Complex.conjCLE p.2)
      exact contDiff_fst.add (Complex.conjCLE.contDiff.comp contDiff_snd)
  · intro a
    cases a
    · show ContDiff ℝ ⊤ (fun x : ℂ => -x)
      exact contDiff_id.neg
    · show ContDiff ℝ ⊤ (fun x : ℂ => -Complex.conjCLE x)
      exact (Complex.conjCLE.contDiff).neg
  · intro v w
    have hf : ∀ v, OMA.S_mo_338023.field OMA.mm v = fun _ => v := by
      intro v
      funext x
      show fderiv ℝ (fun y : ℂ => x + y) 0 v = v
      rw [fderiv_const_add]
      simp
    simp [OMA.S_mo_338023.bracket, hf, VectorField.lieBracket]
  · rintro ⟨J, h0, -, hL, hR⟩
    have h1 := hL true false 0 0 1
    have h2 := hR false true 0 0 1
    have e1 : fderiv ℝ (OMA.mm true false 0) 0 = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      have h3 : OMA.mm true false 0 = fun y => (Complex.conjCLE : ℂ →L[ℝ] ℂ) y := by
        funext y
        simp [OMA.mm]
      rw [h3]
      exact ContinuousLinearMap.fderiv _
    have e2 : fderiv ℝ (fun t => OMA.mm false true t 0) 0 = ContinuousLinearMap.id ℝ ℂ := by
      have h3 : (fun t => OMA.mm false true t 0) = fun t : ℂ => t := by
        funext t
        simp [OMA.mm]
      rw [h3]
      exact fderiv_id'
    have hm : OMA.mm true false 0 0 = 0 := by simp [OMA.mm]
    have hm2 : OMA.mm false true 0 0 = 0 := by simp [OMA.mm]
    rw [e1, h0, hm] at h1
    rw [e2, h0, hm2] at h2
    simp at h1 h2
    have h4 : (-Complex.I) = Complex.I := h1.trans h2.symm
    have h5 := congrArg Complex.im h4
    simp at h5
    norm_num at h5
