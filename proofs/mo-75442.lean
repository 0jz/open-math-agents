import OMAStatements.S_mo_75442
import Mathlib

theorem OMA.S_mo_75442_sq (c : TrivSqZeroExt ℚ ℚ) :
    (c - TrivSqZeroExt.inl (TrivSqZeroExt.fst c)) ^ 2 = 0 := by
  ext <;> simp [pow_two]

open AlgebraicGeometry CategoryTheory Opposite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75442.main) := by
  intro h
  let R : CommRingCat.{0} := CommRingCat.of (TrivSqZeroExt ℚ ℚ)
  let φ : R ⟶ R := CommRingCat.ofHom
    ((TrivSqZeroExt.inlHom ℚ ℚ).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)
  have hle : OMA.S_mo_75442.nisnevichTopology ≤ Scheme.fpqcTopology := by
    apply Precoverage.toGrothendieck_mono
    intro X S hS
    exact Scheme.proetalePrecoverage_le_fpqcPrecoverage _
      (Scheme.etalePrecoverage_le_proetalePrecoverage _ hS.1)
  have : OMA.S_mo_75442.nisnevichTopology.Subcanonical := .of_le hle
  have hsh := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := OMA.S_mo_75442.nisnevichTopology) (yoneda.obj (Spec R))
  have hinj := h (yoneda.obj (Spec R)) hsh (Spec R)
  have hne : Spec.map φ ≠ 𝟙 (Spec R) := by
    intro e
    rw [← Spec.map_id, Spec.map_injective.eq_iff] at e
    have := congrArg (fun f => (f.hom (TrivSqZeroExt.inr (1:ℚ) : TrivSqZeroExt ℚ ℚ)).snd) e
    change TrivSqZeroExt.snd (TrivSqZeroExt.inl (TrivSqZeroExt.fst
      (TrivSqZeroExt.inr (1:ℚ) : TrivSqZeroExt ℚ ℚ)) : TrivSqZeroExt ℚ ℚ) = 1 at this
    simp at this
  have hφ : (Spec.map φ).appTop = (Scheme.ΓSpecIso R).hom ≫ φ ≫ (Scheme.ΓSpecIso R).inv := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality]; simp
  apply hne
  apply hinj
  funext x
  let ι := (Spec R).fromSpecResidueField x
  show ι ≫ Spec.map φ = ι ≫ 𝟙 _
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, Category.id_comp, hφ]
  have hred : IsReduced Γ(Spec ((Spec R).residueField x), ⊤) := inferInstance
  ext a
  obtain ⟨b, rfl⟩ : ∃ b, (Scheme.ΓSpecIso R).inv b = a :=
    ⟨(Scheme.ΓSpecIso R).hom a, by simp⟩
  simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  let ψ := ((Scheme.ΓSpecIso R).inv ≫ ι.appTop).hom
  have key : ψ (b - φ b) = 0 := by
    apply IsNilpotent.eq_zero
    refine ⟨2, ?_⟩
    rw [← map_pow]
    have : (b - φ b) ^ 2 = 0 := by
      change ((b : TrivSqZeroExt ℚ ℚ) - TrivSqZeroExt.inl (TrivSqZeroExt.fst b)) ^ 2 = 0
      exact OMA.S_mo_75442_sq b
    rw [this, map_zero]
  rw [map_sub, sub_eq_zero] at key
  exact key.symm
