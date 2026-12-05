import OMAStatements.S_mo_366614
import Mathlib

lemma OMA.not_diff_conj : ¬ Differentiable ℂ (fun z : ℂ => (starRingEnd ℂ) z) := by
  intro h
  obtain ⟨L, hL⟩ := h 0
  have h1 := hL.restrictScalars ℝ
  have h2 : HasFDerivAt (fun z : ℂ => (starRingEnd ℂ) z) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 :=
    Complex.conjCLE.hasFDerivAt
  have h3 := h1.unique h2
  have e1 : L 1 = 1 := by simpa using DFunLike.congr_fun h3 1
  have eI : L Complex.I = -Complex.I := by simpa using DFunLike.congr_fun h3 Complex.I
  have hI : L Complex.I = Complex.I := by
    have h := L.map_smul Complex.I (1 : ℂ)
    rw [e1, smul_eq_mul, mul_one] at h
    exact h
  rw [hI] at eI
  have : Complex.I = 0 := by linear_combination (1 / 2 : ℂ) * eI
  exact Complex.I_ne_zero this

theorem OMA.solution : type_of% @OMA.S_mo_366614.main := by
  refine ⟨fun z => (starRingEnd ℂ) z, Complex.continuous_conj, OMA.not_diff_conj, ?_⟩
  refine ⟨fun A _ _ _ ε _ z =>
    { toFun := fun a => ⟨a.val + algebraMap ℂ A ((starRingEnd ℂ) z - z), by
        have := a.property; simp [this]⟩
      invFun := fun b => ⟨b.val - algebraMap ℂ A ((starRingEnd ℂ) z - z), by
        have := b.property; simp [this]⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp) }, ?_, ?_⟩
  · intro A B _ _ _ _ _ _ ε δ hε hδ g hg z a
    change g a.val + algebraMap ℂ B ((starRingEnd ℂ) z - z) =
      g (a.val + algebraMap ℂ A ((starRingEnd ℂ) z - z))
    rw [map_add, AlgHom.commutes]
  · intro ε hε z a
    change (a.val + algebraMap ℂ (DualNumber ℂ) ((starRingEnd ℂ) z - z)).snd = a.val.snd
    simp [TrivSqZeroExt.algebraMap_eq_inl]
