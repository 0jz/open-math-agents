import OMAStatements.S_mo_475212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475212.main := by
  intro R _ hfg
  obtain ⟨N, hN⟩ : ∃ N : ℕ, nilradical R ^ N = ⊥ :=
    hfg.isNilpotent_iff_le_nilradical.mpr le_rfl
  have hb : (nilradical R ^ N • ⊤ : Submodule R R) = ⊥ := by
    rw [hN]; exact Submodule.bot_smul _
  refine ⟨⟨N, hN⟩, ?_⟩
  have h1 : IsHausdorff (nilradical R) R := by
    refine ⟨fun x hx => ?_⟩
    have := hx N
    rw [hb, SModEq.bot] at this
    exact this
  have h2 : IsPrecomplete (nilradical R) R := by
    refine ⟨fun f hf => ⟨f N, fun n => ?_⟩⟩
    rcases le_total n N with h | h
    · exact hf h
    · have := hf h
      rw [hb, SModEq.bot] at this
      rw [this]
  exact { h1, h2 with }
