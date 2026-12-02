import OMAStatements.S_mo_439386
import Mathlib

open OMA.S_mo_439386 in
theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hx hx1 g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  have hgx : x * g = g * x := hg x rfl
  have hc : ∀ n : G, n ∈ conjSub g H ↔ g⁻¹ * n * g ∈ H := by
    intro n
    constructor
    · rintro ⟨m, hm, rfl⟩
      simpa [MulAut.conj_apply, mul_assoc] using hm
    · intro hn
      exact ⟨g⁻¹ * n * g, hn, by simp [MulAut.conj_apply, mul_assoc]⟩
  rcases hTI g with h | h
  · exfalso
    apply hx1
    have hmem : x ∈ H ⊓ conjSub g H := by
      refine ⟨hx, (hc x).2 ?_⟩
      rw [mul_assoc, hgx, ← mul_assoc, inv_mul_cancel, one_mul]
      exact hx
    rw [h] at hmem
    simpa using hmem
  · rw [Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · intro hn
      have : g * n * g⁻¹ ∈ conjSub g H := by
        rw [hc]; simpa [mul_assoc] using hn
      rw [h] at this
      exact this
    · intro hn
      have : g * n * g⁻¹ ∈ conjSub g H := by rw [h]; exact hn
      rw [hc] at this
      simpa [mul_assoc] using this
