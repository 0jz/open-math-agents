import OMAStatements.S_mo_45772
import Mathlib

theorem OMA.aux45772 (G H : Type*) [Group G] [Group H] [IsSimpleGroup G]
    (hGH : ¬ ∃ K : Subgroup H, Nonempty (G ≃* K)) (f : G →* H) : f = 1 := by
  rcases (MonoidHom.normal_ker f).eq_bot_or_eq_top with h | h
  · exact absurd ⟨f.range, ⟨MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff f).mp h)⟩⟩ hGH
  · ext x
    have : x ∈ f.ker := h ▸ Subgroup.mem_top x
    simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _ _ _ h1 h2
  have e1 : Nat.card (G →* H) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨1, fun f => OMA.aux45772 G H h1 f⟩
  have e2 : Nat.card (H →* G) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨1, fun f => OMA.aux45772 H G h2 f⟩
  rw [e1, e2]
