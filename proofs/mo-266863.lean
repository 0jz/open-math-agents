import OMAStatements.S_mo_266863
import Mathlib

open OMA.S_mo_266863

private theorem regular_mono {E : Type*} [Field E] [Algebra ℂ E] {n m : ℕ}
    {R S : Subring E} (h : R ≤ S) : regular n m R ≤ regular n m S := by
  apply AddSubgroup.closure_mono
  rintro s ⟨a, ha, t, ht, hs⟩
  exact ⟨a, h ha, t, fun j i => h (ht j i), hs⟩

private theorem global_lift {E : Type*} [Field E] [Algebra ℂ E] {n m : ℕ}
    {K : IntermediateField ℂ E} {s : Forms n E} (h : Global K n m s) :
    Global (⊤ : IntermediateField ℂ E) n m s := by
  intro R hC hR hv
  let S := R ⊓ K.toSubfield.toSubring
  have hS : s ∈ regular n m S := by
    apply h S (fun z => ⟨hC z, K.algebraMap_mem z⟩) inf_le_right
    intro x hx
    rcases hv x (by simp) with h' | h'
    · exact Or.inl ⟨h', hx⟩
    · exact Or.inr ⟨h', K.inv_mem hx⟩
  exact regular_mono (show S ≤ R from inf_le_left) hS

theorem OMA.solution : type_of% @OMA.S_mo_266863.main := by
  rintro E _ _ _ K _ n ⟨m, hm, s, hs, hgl, f, hf, hb, hall⟩
  exact ⟨m, hm, s, hs, global_lift hgl, f, by simp, hb, fun i => global_lift (hall i)⟩
