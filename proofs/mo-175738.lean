import OMAStatements.S_mo_175738

namespace OMA.S_mo_175738

lemma double_cases : ∀ x : ZMod 4 × ZMod 2, x + x = 0 ∨ x + x = (2, 0) := by
  decide

end OMA.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h : ((1, 0) : ZMod 4 × ZMod 2) + (1, 0) = (2, 0) := by decide
  have hn : ((2, 0) : ZMod 4 × ZMod 2) ≠ 0 := by decide
  have hf := OMA.S_mo_175738.double_cases (f (1, 0))
  rw [← map_add, h] at hf
  exact hf.resolve_left (fun hz => hn (f.injective (hz.trans (map_zero f).symm)))
