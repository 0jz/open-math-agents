import OMAStatements.S_arxiv_1907_08344
import Mathlib

namespace OMA.S_arxiv_1907_08344

private lemma main_proof : ∀ {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (_ : I.radical = IsLocalRing.maximalIdeal R) (N : ℕ),
    Module.length R (R ⧸ (I ⊓ IsLocalRing.maximalIdeal R ^ N)) ≤
      Module.length R (R ⧸ I) + Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ N) := by
  intro R _ _ _ I _ N
  set J := IsLocalRing.maximalIdeal R ^ N
  let f : R →ₗ[R] (R ⧸ I) × (R ⧸ J) := (Submodule.mkQ I).prod (Submodule.mkQ J)
  have hker : LinearMap.ker f = I ⊓ J := by
    ext x
    simp [f]
  let g : (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
    Submodule.liftQ (I ⊓ J) f (hker ▸ le_rfl)
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  calc Module.length R (R ⧸ (I ⊓ J))
      ≤ Module.length R ((R ⧸ I) × (R ⧸ J)) := Module.length_le_of_injective g hginj
    _ = Module.length R (R ⧸ I) + Module.length R (R ⧸ J) := Module.length_prod R (R ⧸ I) (R ⧸ J)

end OMA.S_arxiv_1907_08344

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := OMA.S_arxiv_1907_08344.main_proof
