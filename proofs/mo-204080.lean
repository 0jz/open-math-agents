import OMAStatements.S_mo_204080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  let f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  let R0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-(1/2 : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let L1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let L2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let T0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight L1 + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight L2
  have hf : ∀ p : ℝ × ℝ, f p = (p.1, -p.2) := fun p => rfl
  have hR : ∀ p : ℝ × ℝ, R0 p = (-(1/2) * p.2, 0) := fun p => by simp [R0]
  have hT : ∀ a b : ℝ × ℝ, T0 a b = (a.2 * (b.1 + b.2) + a.1 * b.2, 0) := by
    intro a b
    simp [T0, L1, L2]
  refine ⟨f, fun _ => (1, 0), fun _ => R0, fun _ => T0, ?_, map_zero f, f.contDiff,
    contDiff_const, contDiff_const, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [hf, hf]
    simp
  · intro x
    simp [OMA.S_mo_204080.pullVector, hf]
  · intro x a b
    show T0 a b = T0 b a
    simp only [hT]
    rw [Prod.mk.injEq]
    exact ⟨by ring, rfl⟩
  · intro x a
    show f (R0 (f a)) - R0 a = T0 (1, 0) a
    simp only [hf, hR, hT]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  · intro x
    refine ⟨(0, 1), ?_⟩
    show f (R0 (f (0, 1))) - R0 (0, 1) ≠ 0
    simp only [hf, hR]
    intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1
  · rintro ⟨Q, hQ⟩
    have h : f (Q (f 0) (f (0, 1)) (f (0, 1))) - Q 0 (0, 1) (0, 1) = T0 (0, 1) (0, 1) :=
      hQ 0 (0, 1) (0, 1)
    have e : f ((0, 1) : ℝ × ℝ) = -((0, 1) : ℝ × ℝ) := by
      rw [hf]
      refine Prod.ext ?_ ?_ <;> simp
    have e2 : Q 0 (-((0, 1) : ℝ × ℝ)) (-((0, 1) : ℝ × ℝ)) = Q 0 (0, 1) (0, 1) := by
      simp only [map_neg, neg_apply, neg_neg]
    rw [map_zero, e, e2, hT, hf] at h
    have h1 := congrArg Prod.fst h
    simp at h1
