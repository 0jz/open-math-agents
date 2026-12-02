import OMAStatements.S_mo_99685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99685.main := by
  intro X _
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h e he
    have hv : ∀ x, e x = 0 ∨ e x = 1 := by
      intro x
      have h1 : e x * e x = e x := by
        have := congrArg (fun f : C(X, ℝ) => f x) he
        simpa using this
      have : e x * (e x - 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by linarith)
    have hcl : IsClopen (e ⁻¹' {1}) := by
      constructor
      · exact isClosed_singleton.preimage e.continuous
      · have : e ⁻¹' {1} = e ⁻¹' Set.Ioi (1 / 2) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi]
          rcases hv x with h2 | h2 <;> rw [h2] <;> norm_num
        rw [this]
        exact isOpen_Ioi.preimage e.continuous
    rcases h _ hcl with h2 | h2
    · left
      ext x
      rcases hv x with h3 | h3
      · simpa using h3
      · exfalso
        have : x ∈ e ⁻¹' {1} := by simp [h3]
        rw [h2] at this
        exact this
    · right
      ext x
      have : x ∈ e ⁻¹' {1} := by rw [h2]; trivial
      simpa using this
  · intro h s hs
    let e : C(X, ℝ) := ⟨s.indicator 1, hs.continuous_indicator continuous_const⟩
    have he : e * e = e := by
      ext x
      simp only [ContinuousMap.mul_apply]
      show s.indicator 1 x * s.indicator 1 x = s.indicator (1 : X → ℝ) x
      by_cases hx : x ∈ s <;> simp [hx]
    rcases h e he with h2 | h2
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have := congrArg (fun f : C(X, ℝ) => f x) h2
      change s.indicator (1 : X → ℝ) x = 0 at this
      simp [hx] at this
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have := congrArg (fun f : C(X, ℝ) => f x) h2
      change s.indicator (1 : X → ℝ) x = 1 at this
      simp [hx] at this
