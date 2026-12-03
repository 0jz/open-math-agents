import Mathlib

/-! # Subset of a Hilbert scheme consisting of smooth subvarieties
https://mathoverflow.net/questions/264263

Family form, applied to the projection of the universal closed subscheme.
We use the pointwise fiber criterion: for a flat morphism locally of finite
presentation, a fiber is smooth over its residue field precisely when the
morphism is smooth at each point lying above that base point.
-/

namespace OMA.S_mo_264263
open AlgebraicGeometry CategoryTheory

theorem main : ∀ {Z H : Scheme} (p : Z ⟶ H) [Flat p] [IsProper p]
    [LocallyOfFinitePresentation p],
    IsOpen {h : H | ∀ z : Z, p z = h → (p.stalkMap z).hom.FormallySmooth} := by
  sorry

end OMA.S_mo_264263
