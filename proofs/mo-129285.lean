import OMAStatements.S_mo_129285

open OMA.S_mo_129285
open scoped TensorProduct

namespace OMA129285

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

abbrev U (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] := UniversalEnvelopingAlgebra k L
local instance : LieRing (U k L) := LieRing.ofAssociativeRing
abbrev i (x : L) : U k L := UniversalEnvelopingAlgebra.ι k x
noncomputable abbrev D := envelopingComul k L
noncomputable abbrev S := envelopingAntipode k L

lemma comul_i (x : L) : D (i (k := k) x) = i x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] i x := by
  change envelopingComul k L _ = _
  unfold envelopingComul
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma anti_i (x : L) : S (i (k := k) x) = -i x := by
  change envelopingAntipode k L _ = _
  unfold envelopingAntipode
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma anti_one : S (1 : U k L) = 1 := by
  change envelopingAntipode k L _ = _
  unfold envelopingAntipode
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
  rfl

lemma anti_mul (a b : U k L) : S (a * b) = S b * S a := by
  change envelopingAntipode k L _ = _
  unfold envelopingAntipode
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  rfl

lemma i_lie (x y : L) : i (k := k) ⁅x,y⁆ = i x * i y - i y * i x :=
  (UniversalEnvelopingAlgebra.ι k).map_lie x y

lemma image_min (C : LieSubalgebra k L) (H : Subalgebra k (U k L))
    (h : ∀ x ∈ C, i x ∈ H) : envelopingImage k L C ≤ H := by
  let : LieRing H := LieRing.ofAssociativeRing
  let f : C →ₗ⁅k⁆ H :=
    { toLinearMap := (((UniversalEnvelopingAlgebra.ι k).comp C.incl).toLinearMap).codRestrict H.toSubmodule
        (fun x => h x x.property)
      map_lie' := by
        intro x y
        apply Subtype.ext
        exact i_lie (x : L) (y : L) }
  have e : H.val.comp (UniversalEnvelopingAlgebra.lift k f) =
      UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp C.incl) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rintro _ ⟨v, rfl⟩
  change (UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp C.incl)) v ∈ H
  rw [← e]
  exact (UniversalEnvelopingAlgebra.lift k f v).property

lemma i_image {C : LieSubalgebra k L} {x : L} (hx : x ∈ C) : i x ∈ envelopingImage k L C := by
  refine ⟨UniversalEnvelopingAlgebra.ι k (⟨x,hx⟩ : C), ?_⟩
  change UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp C.incl)
    (UniversalEnvelopingAlgebra.ι k (⟨x,hx⟩ : C)) = i x
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma K_sq (x y : L) : hopfCommutator k L (i x * i x) (i y) = i ⁅x, ⁅x,y⁆⁆ := by
  rw [i_lie, i_lie]
  unfold hopfCommutator
  dsimp only
  simp only [map_mul, comul_i, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
    anti_i, anti_one, anti_mul, TensorProduct.lift.tmul, LinearMap.mul_apply_apply]
  noncomm_ring

lemma subset_hopfClosure (s : Set (U k L)) : s ⊆ hopfClosure k L s := by
  intro z hz
  change z ∈ (sInf {H | IsHopfSubalgebra k L H ∧ s ⊆ (H : Set (U k L))} : Subalgebra k (U k L))
  rw [Algebra.mem_sInf]
  rintro H ⟨_,h⟩
  exact h hz

noncomputable def line (x : L) : LieSubalgebra k L where
  toSubmodule := Submodule.span k {x}
  lie_mem' := by
    intro a b ha hb
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp [smul_lie, lie_smul]

lemma line_self (x : L) : x ∈ line (k := k) x :=
  Submodule.subset_span (Set.mem_singleton x)

lemma bracket_line (x y : L) : bracketSubalgebra k L (line x) (line y) ≤ line ⁅x,y⁆ := by
  apply LieSubalgebra.lieSpan_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp (show a ∈ Submodule.span k {x} from ha)
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp (show b ∈ Submodule.span k {y} from hb)
  rw [smul_lie, lie_smul]
  exact (line _).smul_mem r ((line _).smul_mem s (line_self _))

abbrev M (R : Type*) := Matrix (Fin 3) (Fin 3) R

variable {R : Type*} [CommRing R]
def E (a b : Fin 3) : M R := Matrix.single a b 1

lemma mul_one_comm : (E 0 1 + E 1 2 : M R) * E 2 2 - E 2 2 * (E 0 1 + E 1 2) = E 1 2 := by
  simp [add_mul, mul_add, E]

lemma mul_two_comm : (E 0 1 + E 1 2 : M R) * E 1 2 - E 1 2 * (E 0 1 + E 1 2) = E 0 2 := by
  simp [add_mul, mul_add, E]

lemma first_central : (E 0 0 : M R) * E 1 2 = E 1 2 * E 0 0 := by
  simp [E]

lemma second_not_central [Nontrivial R] : (E 0 0 : M R) * E 0 2 ≠ E 0 2 * E 0 0 := by
  intro h
  have e := congrArg (fun m : M R => m 0 2) h
  simp [E] at e

end OMA129285

open OMA129285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129285.main) := by
  intro h
  let K := ULift.{_} ℚ
  let R := ULift.{_} ℚ
  let f : K →+* R := (ULift.ringEquiv.symm : ℚ ≃+* R).toRingHom.comp
    (ULift.ringEquiv : K ≃+* ℚ).toRingHom
  let : Algebra K (M R) := Algebra.compHom (M R) f
  let : LieRing (M R) := LieRing.ofAssociativeRing
  let x : M R := E 0 1 + E 1 2
  let y : M R := E 2 2
  let A : LieSubalgebra K (M R) := line x
  let B : LieSubalgebra K (M R) := line y
  let H : Subalgebra K (M R) := Subalgebra.centralizer K {E 0 0}
  let ev : U K (M R) →ₐ[K] M R := UniversalEnvelopingAlgebra.lift K (LieHom.id : M R →ₗ⁅K⁆ M R)
  have hev (z : M R) : ev (i z) = z := by
    change UniversalEnvelopingAlgebra.lift K _ (UniversalEnvelopingAlgebra.ι K z) = z
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have e := h K (M R) A B
  have hxy : ⁅x,y⁆ = E 1 2 := mul_one_comm
  have hxxy : ⁅x,⁅x,y⁆⁆ = E 0 2 := by
    rw [hxy]
    exact mul_two_comm
  have hm : envelopingImage K (M R) (bracketSubalgebra K (M R) A B) ≤ H.comap ev := by
    apply image_min
    intro z hz
    change ev (i z) ∈ H
    rw [hev]
    have hz' := bracket_line (k := K) x y hz
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp
      (show z ∈ Submodule.span K {⁅x,y⁆} from hz')
    apply H.smul_mem
    rw [hxy]
    apply (Subalgebra.mem_centralizer_iff K).mpr
    rintro _ ⟨⟩
    exact first_central
  have ha : i (k := K) x ∈ envelopingImage K (M R) A := i_image (line_self x)
  have hb : i (k := K) y ∈ envelopingImage K (M R) B := i_image (line_self y)
  have hmem : i (k := K) ⁅x,⁅x,y⁆⁆ ∈ envelopingImage K (M R) (bracketSubalgebra K (M R) A B) := by
    rw [e]
    apply subset_hopfClosure
    exact ⟨_, (envelopingImage K (M R) A).mul_mem ha ha, _, hb, K_sq x y⟩
  have hf : ev (i ⁅x,⁅x,y⁆⁆) ∈ H := hm hmem
  rw [hev, hxxy] at hf
  exact second_not_central ((Subalgebra.mem_centralizer_iff K).mp hf (E 0 0) (Set.mem_singleton _))
