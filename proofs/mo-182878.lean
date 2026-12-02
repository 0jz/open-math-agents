import OMAStatements.S_mo_182878

namespace OMA.S_mo_182878

lemma hits_iff_compl_outside {n : ℕ} (A : Finset (Finset (Fin n)))
    (T : Finset (Fin n)) : Hits A T ↔ Tᶜ ∉ upperClosure (A : Set (Finset (Fin n))) := by
  classical
  constructor
  · intro h hu
    obtain ⟨a, ha, hsub⟩ := mem_upperClosure.mp hu
    obtain ⟨x, hx⟩ := h a ha
    have hx' := Finset.mem_inter.mp hx
    exact Finset.mem_compl.mp (hsub hx'.2) hx'.1
  · intro h a ha
    by_contra hn
    apply h
    apply mem_upperClosure.mpr
    refine ⟨a, ha, ?_⟩
    intro x hx
    exact Finset.mem_compl.mpr (fun ht => hn ⟨x, Finset.mem_inter.mpr ⟨ht, hx⟩⟩)

lemma minimal_hits_iff_maximal_compl {n : ℕ} (A : Finset (Finset (Fin n)))
    (T : Finset (Fin n)) : Minimal (Hits A) T ↔
      Maximal (fun X => X ∉ upperClosure (A : Set (Finset (Fin n)))) Tᶜ := by
  constructor
  · intro h
    refine ⟨(hits_iff_compl_outside A T).mp h.1, ?_⟩
    intro S hS hTS
    have hST : Sᶜ ≤ T := by simpa using compl_le_compl hTS
    have hH : Hits A Sᶜ := (hits_iff_compl_outside A Sᶜ).mpr (by simpa using hS)
    simpa using compl_le_compl (h.2 hH hST)
  · intro h
    refine ⟨(hits_iff_compl_outside A T).mpr h.1, ?_⟩
    intro S hS hST
    have hc := h.2 ((hits_iff_compl_outside A S).mp hS) (compl_le_compl hST)
    simpa using compl_le_compl hc

end OMA.S_mo_182878

open OMA.S_mo_182878

theorem OMA.solution : type_of% @OMA.S_mo_182878.main := by
  intro n A _
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    exact (minimal_hits_iff_maximal_compl A T).mp hT
  · intro T _ U _ h
    simpa using congrArg (fun X : Finset (Fin n) => Xᶜ) h
  · intro S hS
    refine ⟨Sᶜ, ?_, compl_compl S⟩
    exact (minimal_hits_iff_maximal_compl A Sᶜ).mpr (by simpa using hS)
