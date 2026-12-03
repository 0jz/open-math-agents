import OMAStatements.S_mo_253244
import Mathlib


theorem OMA.W291.aux : type_of% @OMA.S_mo_253244.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ ρ z
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have := congrArg SemidirectProduct.left (h (SemidirectProduct.inl a))
        simpa using this
      · have h1 := congrArg SemidirectProduct.left (h (SemidirectProduct.inr b))
        have h2 := congrArg SemidirectProduct.right (h (SemidirectProduct.inr b))
        simp at h1 h2
        exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ g
      ext
      · simp only [SemidirectProduct.mul_left]
        rw [(h2 g.right).1, ← h1 g.left]
      · simp only [SemidirectProduct.mul_right]
        exact (h2 g.right).2
  · intro A B _ _ ρ
    constructor
    · rintro ⟨e⟩ b a
      have h : (SemidirectProduct.inr b : SemidirectProduct A B ρ) * SemidirectProduct.inl a
          = SemidirectProduct.inl a * SemidirectProduct.inr b := by
        apply e.injective
        rw [map_mul, map_mul, mul_comm]
      have := congrArg SemidirectProduct.left h
      simpa using this
    · intro h
      have hρ : ρ = 1 := by
        ext b a
        exact h b a
      subst hρ
      exact ⟨SemidirectProduct.mulEquivProd⟩

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := OMA.W291.aux
