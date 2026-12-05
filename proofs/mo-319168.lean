import OMAStatements.S_mo_319168
import Mathlib

namespace Aux319168

lemma prod_ite_mem_const (n : ℕ) (S : Finset (Fin n)) (q : ℕ) :
    ∏ i : Fin n, (if i ∈ S then 1 else q) = q ^ (n - S.card) := by
  have h : (Finset.univ.filter (fun i : Fin n => ¬ i ∈ S)) = Sᶜ := by ext i; simp
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, h, Finset.card_compl,
    Fintype.card_fin]

def cover (n k d : ℕ) : Finset (Fin n → Fin d → Bool) :=
  ((Finset.univ : Finset (Fin d → Bool)) ×ˢ
    (Finset.univ : Finset (Fin n)).powersetCard (k + 1)).biUnion
    (fun ws => Fintype.piFinset
      (fun i : Fin n => if i ∈ ws.2 then ({ws.1} : Finset (Fin d → Bool)) else Finset.univ))

lemma card_cover (n k d : ℕ) :
    (cover n k d).card ≤ (2 ^ d) * n.choose (k + 1) * (2 ^ d) ^ (n - (k + 1)) := by
  have h2 : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  calc (cover n k d).card
      ≤ ∑ ws ∈ ((Finset.univ : Finset (Fin d → Bool)) ×ˢ
          (Finset.univ : Finset (Fin n)).powersetCard (k + 1)),
          (Fintype.piFinset (fun i : Fin n =>
            if i ∈ ws.2 then ({ws.1} : Finset (Fin d → Bool)) else Finset.univ)).card :=
        Finset.card_biUnion_le
    _ = ∑ ws ∈ ((Finset.univ : Finset (Fin d → Bool)) ×ˢ
          (Finset.univ : Finset (Fin n)).powersetCard (k + 1)), (2 ^ d) ^ (n - (k + 1)) := by
        refine Finset.sum_congr rfl (fun ws hws => ?_)
        have hc : ws.2.card = k + 1 :=
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp hws).2).2
        rw [Fintype.card_piFinset, ← hc, ← prod_ite_mem_const]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        split_ifs
        · simp
        · rw [Finset.card_univ, h2]
    _ = (2 ^ d) * n.choose (k + 1) * (2 ^ d) ^ (n - (k + 1)) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_univ,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, h2]

end Aux319168

theorem OMA.solution : type_of% @OMA.S_mo_319168.main := by
  intro n k d hkn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_trans (Finset.card_le_card ?_) (Aux319168.card_cover n k d)
  intro a ha
  obtain ⟨w, hw⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hw)
  rw [Aux319168.cover, Finset.mem_biUnion]
  refine ⟨(w, S), ?_, ?_⟩
  · rw [Finset.mem_product]
    exact ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
  · rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ S
    · have h3 := (Finset.mem_filter.mp (hS hi)).2
      simp [hi, h3]
    · simp [hi]
