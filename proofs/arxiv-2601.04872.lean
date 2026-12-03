import OMAStatements.S_arxiv_2601_04872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J h
  let f := (QuotientGroup.mk' H).comp J.subtype
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, ha⟩ := h (QuotientGroup.mk g)
    have hm : (a : Γ)⁻¹ * g ∈ J := QuotientGroup.eq.mp ha
    refine ⟨⟨_, hm⟩, ?_⟩
    change (QuotientGroup.mk' H) ((a : Γ)⁻¹ * g) = _
    simp [a.property]
  have hk : f.ker = (H ⊓ J).subgroupOf J := by
    ext x
    change (QuotientGroup.mk' H) (x : Γ) = 1 ↔ (x : Γ) ∈ H ∧ (x : Γ) ∈ J
    simp [x.property]
  unfold Subgroup.relIndex Subgroup.index
  rw [← hk]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hs).symm.toEquiv
