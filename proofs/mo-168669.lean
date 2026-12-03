import OMAStatements.S_mo_168669
import Mathlib

open Set OMA.S_mo_168669

private lemma branch (f : ℝ → ℝ × ℝ) (hf : Continuous f) : IsConnected (f '' univ) :=
  isConnected_univ.image f hf.continuousOn

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  have hs (y : ℝ) : (Real.sqrt (1+y^2))^2 = 1+y^2 := Real.sq_sqrt (by positivity)
  have ht (y : ℝ) : 0 < Real.sqrt (1+y^2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert branch (fun y => (Real.sqrt (1+y^2), y)) (by fun_prop) using 1
    ext ⟨x,y⟩
    constructor
    · rintro ⟨h,hx⟩
      refine ⟨y, trivial, Prod.ext ?_ rfl⟩
      change Real.sqrt (1+y^2) = x
      change x^2-y^2=1 at h
      change 0<x at hx
      nlinarith [hs y, ht y, sq_nonneg (Real.sqrt (1+y^2)-x)]
    · rintro ⟨t,-,e⟩
      cases e
      simp [pos, neg, hs] at *; field_simp
      linarith [ht y]
  · convert branch (fun y => (-Real.sqrt (1+y^2), y)) (by fun_prop) using 1
    ext ⟨x,y⟩
    constructor
    · rintro ⟨h,hx⟩
      refine ⟨y, trivial, Prod.ext ?_ rfl⟩
      change -Real.sqrt (1+y^2) = x
      change x^2-y^2=1 at h
      change x<0 at hx
      nlinarith [hs y, ht y, sq_nonneg (Real.sqrt (1+y^2)+x)]
    · rintro ⟨t,-,e⟩
      cases e
      simp [pos, neg, hs] at *; field_simp
      linarith [ht y]
  · exact Set.disjoint_left.2 fun p hp hn => (lt_asymm hp.2 hn.2)
  · ext p
    change ((_ ∧ _) ∨ (_ ∧ _)) ↔ _
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      rcases lt_trichotomy p.1 0 with h'|h'|h'
      · exact Or.inr ⟨h,h'⟩
      · change p.1^2-p.2^2=1 at h
        nlinarith [sq_nonneg p.2]
      · exact Or.inl ⟨h,h'⟩
