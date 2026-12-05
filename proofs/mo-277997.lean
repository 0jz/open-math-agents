import OMAStatements.S_mo_277997
import Mathlib

open scoped Cardinal
open OMA.S_mo_277997

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := by
  intro S a n
  constructor
  · intro hfin
    classical
    haveI : Fintype (Structures a n) := Fintype.ofFinite _
    haveI : Fintype (IsoTypes a n) := Fintype.ofFinite _
    have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Equiv.Perm (Fin n)) (Structures a n)
    have hfix : ∀ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ) =
        Fintype.card (MulAction.fixedBy (Structures a n) σ) := by
      intro σ
      rw [← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro R
      rw [MulAction.mem_fixedBy]
      constructor
      · intro h
        funext t
        exact h t
      · intro h t
        exact congrFun h t
    rw [Nat.card_eq_fintype_card]
    simp_rw [hfix]
    rw [hB, Fintype.card_perm, Fintype.card_fin]
    exact (Nat.mul_div_cancel _ (Nat.factorial_pos n)).symm
  · intro hinf
    have h1 : #(Structures a n) = 2 ^ #(Tuples a n) := by
      rw [Cardinal.mk_arrow]
      simp
    apply le_antisymm
    · rw [← h1]
      exact Cardinal.mk_quotient_le
    · by_contra hlt
      rw [not_le] at hlt
      have h2 : #(Structures a n) ≤ #(IsoTypes a n) * ℵ₀ := by
        apply Cardinal.mk_le_mk_mul_of_mk_preimage_le
          (fun R : Structures a n => (Quotient.mk'' R : IsoTypes a n))
        intro b
        rw [Cardinal.mk_le_aleph0_iff]
        obtain ⟨R0, rfl⟩ := Quotient.exists_rep b
        have hsub : (fun R : Structures a n => (Quotient.mk'' R : IsoTypes a n)) ⁻¹'
            {Quotient.mk _ R0} ⊆ Set.range (fun σ : Equiv.Perm (Fin n) => σ • R0) := by
          intro R hR
          exact Quotient.exact hR
        exact ((Set.finite_range _).subset hsub).countable.to_subtype
      have h3 : #(IsoTypes a n) * ℵ₀ < 2 ^ #(Tuples a n) := by
        apply Cardinal.mul_lt_of_lt _ hlt _
        · exact le_trans (Cardinal.aleph0_le_mk _) (Cardinal.cantor _).le
        · exact lt_of_le_of_lt (Cardinal.aleph0_le_mk _) (Cardinal.cantor _)
      rw [h1] at h2
      exact absurd (lt_of_le_of_lt h2 h3) (lt_irrefl _)
