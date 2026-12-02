import OMAStatements.S_mo_255073
import Mathlib

namespace OMA.W260

open OMA.S_mo_255073 Finset

universe u

theorem card_fiber {T : Type*} {α : Type*} [Finite T] (φ : T → α) (s : Finset α) :
    (Nat.card {t // φ t ∈ s} : ℤ) = ∑ J ∈ s, (Nat.card {t // φ t = J} : ℤ) := by
  classical
  have := Fintype.ofFinite T
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast
  rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := s) (by intro x hx; simpa using hx)]
  refine Finset.sum_congr rfl fun J hJ => ?_
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [h]; exact hJ

theorem cpos {α : Type*} [Finite α] (a : α) : 0 < Nat.card α := by
  have : Nonempty α := ⟨a⟩
  exact Nat.card_pos

variable {G : Type u} [Group G] [Finite G]

instance finHom : Finite (G →* G) :=
  Finite.of_injective (fun f : G →* G => (f : G → G)) DFunLike.coe_injective

abbrev TH (H : Subgroup G) : Type u := {f : G →* G // ∀ x ∈ H, f x = x}

noncomputable def cge (H : Subgroup G) : ℤ := Nat.card {f : G ≃* G // H ≤ fixedSubgroup f}
noncomputable def ceq (H : Subgroup G) : ℤ := Nat.card {f : G ≃* G // fixedSubgroup f = H}

def e1 (H J : Subgroup G) :
    {f : G →* J // ∀ x ∈ H, (f x : G) = x} ≃ {t : TH H // t.1.range ≤ J} where
  toFun f := ⟨⟨J.subtype.comp f.1, fun x hx => f.2 x hx⟩, by
    rintro _ ⟨x, rfl⟩; exact (f.1 x).2⟩
  invFun t := ⟨t.1.1.codRestrict J (fun x => t.2 ⟨x, rfl⟩), fun x hx => t.1.2 x hx⟩
  left_inv f := by ext; rfl
  right_inv t := by ext; rfl

noncomputable def e2 (H : Subgroup G) :
    {t : TH H // t.1.range = ⊤} ≃ {f : G ≃* G // H ≤ fixedSubgroup f} where
  toFun t := ⟨MulEquiv.ofBijective t.1.1
      ⟨Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp t.2),
        MonoidHom.range_eq_top.mp t.2⟩, fun x hx => t.1.2 x hx⟩
  invFun f := ⟨⟨f.1.toMonoidHom, fun x hx => f.2 hx⟩, MonoidHom.range_eq_top.mpr f.1.surjective⟩
  left_inv t := by ext; rfl
  right_inv f := by ext; rfl

theorem step1 (H : Subgroup G) : containingCount H = cge H := by
  classical
  have h : ∀ J, tableCount H J =
      ∑ J' ∈ Iic J, (Nat.card {t : TH H // t.1.range = J'} : ℤ) := by
    intro J
    have := card_fiber (fun t : TH H => t.1.range) (Iic J)
    simp only [Finset.mem_Iic] at this
    rw [← this]
    unfold tableCount
    rw [Nat.card_congr (e1 H J)]
  have key := IncidenceAlgebra.moebius_inversion_bot (𝕜 := ℤ) _ (tableCount H) h ⊤
  unfold containingCount lowerTransform cge
  rw [← Nat.card_congr (e2 H)]
  convert key.symm

theorem step2 (H : Subgroup G) : exactCount H = ceq H := by
  classical
  have h : ∀ J : Subgroup G, containingCount J = ∑ J' ∈ Ici J, ceq J' := by
    intro J
    have := card_fiber (fun f : G ≃* G => fixedSubgroup f) (Ici J)
    simp only [Finset.mem_Ici] at this
    rw [step1]
    exact this
  have key := IncidenceAlgebra.moebius_inversion_top (𝕜 := ℤ) _ containingCount h H
  unfold exactCount upperTransform
  convert key.symm

theorem step3 (H : Subgroup G) :
    containedCount H = Nat.card {f : G ≃* G // fixedSubgroup f ≤ H} := by
  have := card_fiber (fun f : G ≃* G => fixedSubgroup f) (Iic H)
  simp only [Finset.mem_Iic] at this
  unfold containedCount
  simp_rw [step2]
  exact this.symm

theorem step4 (H : Subgroup G) : upperTransform (fun J => containingCount J ^ 2) H =
    Nat.card {p : (G ≃* G) × (G ≃* G) // fixedSubgroup p.1 ⊓ fixedSubgroup p.2 = H} := by
  classical
  have h : ∀ J : Subgroup G, (fun J => containingCount J ^ 2) J = ∑ J' ∈ Ici J,
      (Nat.card {p : (G ≃* G) × (G ≃* G) // fixedSubgroup p.1 ⊓ fixedSubgroup p.2 = J'} : ℤ) := by
    intro J
    have := card_fiber
      (fun p : (G ≃* G) × (G ≃* G) => fixedSubgroup p.1 ⊓ fixedSubgroup p.2) (Ici J)
    simp only [Finset.mem_Ici, le_inf_iff] at this
    rw [← this]
    show containingCount J ^ 2 = _
    rw [step1, cge, sq, ← Nat.cast_mul, ← Nat.card_prod]
    rw [Nat.card_congr (Equiv.subtypeProdEquivProd
      (p := fun f : G ≃* G => J ≤ fixedSubgroup f) (q := fun f : G ≃* G => J ≤ fixedSubgroup f))]
  have key := IncidenceAlgebra.moebius_inversion_top (𝕜 := ℤ) _ _ h H
  unfold upperTransform
  convert key.symm

theorem step5 (H : Subgroup G) : lowerTransform (fun J => containedCount J ^ 2) H =
    Nat.card {p : (G ≃* G) × (G ≃* G) // fixedSubgroup p.1 ⊔ fixedSubgroup p.2 = H} := by
  classical
  have h : ∀ J : Subgroup G, (fun J => containedCount J ^ 2) J = ∑ J' ∈ Iic J,
      (Nat.card {p : (G ≃* G) × (G ≃* G) // fixedSubgroup p.1 ⊔ fixedSubgroup p.2 = J'} : ℤ) := by
    intro J
    have := card_fiber
      (fun p : (G ≃* G) × (G ≃* G) => fixedSubgroup p.1 ⊔ fixedSubgroup p.2) (Iic J)
    simp only [Finset.mem_Iic, sup_le_iff] at this
    rw [← this]
    show containedCount J ^ 2 = _
    rw [step3, sq, ← Nat.cast_mul, ← Nat.card_prod]
    rw [Nat.card_congr (Equiv.subtypeProdEquivProd
      (p := fun f : G ≃* G => fixedSubgroup f ≤ J) (q := fun f : G ≃* G => fixedSubgroup f ≤ J))]
  have key := IncidenceAlgebra.moebius_inversion_bot (𝕜 := ℤ) _ _ h H
  unfold lowerTransform
  convert key.symm

theorem aux (G : Type u) [Group G] [Finite G] :
    IsSublattice (Set.range (fixedSubgroup (G := G))) ↔ obstruction G = 0 := by
  unfold obstruction
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_implies]
    constructor
    · intro hS H
      split_ifs with he
      · rw [step2, ceq] at he
        have hH : H ∉ Set.range (fixedSubgroup (G := G)) := by
          rintro ⟨f, rfl⟩
          have : (Nat.card {g : G ≃* G // fixedSubgroup g = fixedSubgroup f}) ≠ 0 :=
            (cpos (α := {g : G ≃* G // fixedSubgroup g = fixedSubgroup f}) ⟨f, rfl⟩).ne'
          exact this (by exact_mod_cast he)
        rw [step4, step5]
        have h1 : IsEmpty {p : (G ≃* G) × (G ≃* G) //
            fixedSubgroup p.1 ⊓ fixedSubgroup p.2 = H} :=
          ⟨fun p => hH (p.2 ▸ hS.infClosed ⟨p.1.1, rfl⟩ ⟨p.1.2, rfl⟩)⟩
        have h2 : IsEmpty {p : (G ≃* G) × (G ≃* G) //
            fixedSubgroup p.1 ⊔ fixedSubgroup p.2 = H} :=
          ⟨fun p => hH (p.2 ▸ hS.supClosed ⟨p.1.1, rfl⟩ ⟨p.1.2, rfl⟩)⟩
        simp [Nat.card_of_isEmpty]
      · rfl
    · intro h
      have hk : ∀ H : Subgroup G, H ∉ Set.range (fixedSubgroup (G := G)) →
          upperTransform (fun J => containingCount J ^ 2) H +
            lowerTransform (fun J => containedCount J ^ 2) H = 0 := by
        intro H hH
        have := h H
        rw [if_pos] at this
        · exact this
        · rw [step2, ceq]
          have : IsEmpty {f : G ≃* G // fixedSubgroup f = H} := ⟨fun f => hH ⟨f.1, f.2⟩⟩
          simp [Nat.card_of_isEmpty]
      constructor
      · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
        by_contra hH
        have := hk _ hH
        rw [step4, step5] at this
        have hp : 0 < Nat.card {p : (G ≃* G) × (G ≃* G) //
            fixedSubgroup p.1 ⊔ fixedSubgroup p.2 = fixedSubgroup f ⊔ fixedSubgroup g} :=
          cpos ⟨(f, g), rfl⟩
        omega
      · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
        by_contra hH
        have := hk _ hH
        rw [step4, step5] at this
        have hp : 0 < Nat.card {p : (G ≃* G) × (G ≃* G) //
            fixedSubgroup p.1 ⊓ fixedSubgroup p.2 = fixedSubgroup f ⊓ fixedSubgroup g} :=
          cpos ⟨(f, g), rfl⟩
        omega
  · intro H _
    split_ifs
    · rw [step4, step5]; positivity
    · exact le_refl _

end OMA.W260

theorem OMA.solution : type_of% @OMA.S_mo_255073.main := OMA.W260.aux
