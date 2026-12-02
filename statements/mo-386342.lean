import Mathlib

namespace OMA.S_mo_386342

open scoped TensorProduct

def steinbergSubmodule (R : Type*) [CommRing R] (n : ℕ) :
    Submodule ℤ (⨂[ℤ]^n (Additive Rˣ)) :=
  Submodule.span ℤ
    { t | ∃ (x : Fin n → Additive Rˣ) (i : Fin n) (h : i.1 + 1 < n),
      t = PiTensorProduct.tprod ℤ x ∧
      ((x i).toMul : R) + ((x ⟨i.1 + 1, h⟩).toMul : R) = 1 }

abbrev MilnorK (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  (⨂[ℤ]^n (Additive Rˣ)) ⧸ steinbergSubmodule R n

noncomputable def milnorKMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    MilnorK R n →ₗ[ℤ] MilnorK S n :=
  Submodule.mapQ (steinbergSubmodule R n) (steinbergSubmodule S n)
    (PiTensorProduct.map fun _ => (Units.map f.toMonoidHom).toAdditive.toIntLinearMap)
    (by
      rw [steinbergSubmodule, Submodule.span_le]
      rintro _ ⟨x, i, h, rfl, hx⟩
      refine Submodule.subset_span ⟨_, i, h, PiTensorProduct.map_tprod _ _, ?_⟩
      simpa [← map_add] using congrArg f hx)

theorem main :
    ∀ (A : Type) [CommRing A] [HenselianLocalRing A]
      (l : ℕ) [Fact l.Prime] (_ : IsUnit (l : A)) (n : ℕ),
      Function.Bijective ((milnorKMap (IsLocalRing.residue A) n).rTensor ℤ_[l]) := by
  sorry

end OMA.S_mo_386342
