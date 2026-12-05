import OMAStatements.S_mo_237441
import Mathlib

namespace OMA.Sol237441

open Finset

def tupEquiv (α : Type*) : (Fin 4 → α) ≃ (α × α) × (α × α) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

lemma sq_poly (n : ℕ) :
    (n + 2) * ((n + 1) ^ 2 + (n + 1) * n ^ 2) =
      2 * (n + 2).choose 2 + 12 * (n + 2).choose 3 + 24 * (n + 2).choose 4 := by
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 2
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  have h4 := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h2 h3 h4
  cases n with
  | zero =>
    simp at h2 h3 h4 ⊢
    omega
  | succ k =>
    have e1 : k + 1 + 2 - 3 = k := by omega
    have e2 : k + 1 + 2 - 2 = k + 1 := by omega
    have e3 : k + 1 + 2 - 1 = k + 2 := by omega
    have e4 : k + 1 + 2 - 0 = k + 3 := by omega
    rw [e3, e4] at h2
    rw [e2, e3, e4] at h3
    rw [e1, e2, e3, e4] at h4
    nlinarith [h2, h3, h4]

lemma sq_count {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (hn : Fintype.card α = n + 2) :
    Fintype.card {f : Fin 4 → α // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
      2 * (n + 2).choose 2 + 12 * (n + 2).choose 3 + 24 * (n + 2).choose 4 := by
  rw [← sq_poly]
  have e : {f : Fin 4 → α // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} ≃
      {p : (α × α) × (α × α) //
        p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2} :=
    (tupEquiv α).subtypeEquiv (fun f => Iff.rfl)
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ q : α × α,
      (∑ r : α × α, if q.1 ≠ r.1 ∧ q.1 ≠ r.2 ∧ q.2 ≠ r.1 ∧ q.2 ≠ r.2 then 1 else 0)
        = (#(univ \ {q.1, q.2} : Finset α)) ^ 2 := by
    intro q
    rw [← Finset.card_filter, sq, ← Finset.card_product]
    congr 1
    ext ⟨c, e⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_sdiff, mem_insert,
      mem_singleton, not_or]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨fun h => h1 h.symm, fun h => h3 h.symm⟩, ⟨fun h => h2 h.symm, fun h => h4 h.symm⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨fun h => h1 h.symm, fun h => h2 h.symm, fun h => h3 h.symm, fun h => h4 h.symm⟩
  refine (Finset.sum_congr rfl (fun q _ => h1 q)).trans ?_
  rw [Fintype.sum_prod_type]
  have h2 : ∀ a : α, ∑ b : α, (#(univ \ {a, b} : Finset α)) ^ 2 = (n + 1) ^ 2 + (n + 1) * n ^ 2 := by
    intro a
    rw [← Finset.add_sum_erase univ _ (mem_univ a)]
    congr 1
    · rw [Finset.pair_eq_singleton, Finset.card_univ_sdiff, hn, card_singleton]
      rfl
    · rw [Finset.sum_congr rfl (g := fun _ => n ^ 2)]
      · rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, hn, smul_eq_mul]
        rfl
      · intro b hb
        rw [Finset.card_univ_sdiff, hn, Finset.card_pair (ne_of_mem_erase hb).symm]
        rfl
  refine (Finset.sum_congr rfl (fun a _ => h2 a)).trans ?_
  rw [sum_const, card_univ, hn, smul_eq_mul]

lemma sum_fin_val (n : ℕ) : ∑ c : Fin n, (c : ℕ) = n.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

lemma mul_choose_two (n : ℕ) : n * n.choose 2 = 2 * n.choose 2 + 3 * n.choose 3 := by
  have h := Nat.choose_succ_right_eq n 2
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have a1 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt h2
    have a2 : n.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [a1, a2]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    have e1 : 2 + k - 2 = k := by omega
    rw [e1] at h
    nlinarith [h]

lemma rd_sum (n : ℕ) :
    ∑ a : Fin n, (a : ℕ) * (∑ c : Fin n, if c < a then (c : ℕ) else 0) =
      2 * n.choose 3 + 3 * n.choose 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ a : Fin n, ¬ (Fin.last n < Fin.castSucc a) := fun a => not_lt.mpr (Fin.le_last _)
    have h2 : ¬ (Fin.last n < Fin.last n) := lt_irrefl _
    simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc, h1, h2,
      if_false, add_zero, Fin.castSucc_lt_last, if_true, Fin.val_last]
    rw [ih, sum_fin_val, Nat.choose_succ_succ' n 2, Nat.choose_succ_succ' n 3, mul_choose_two]
    ring

lemma card_lt_fin (n : ℕ) (c : Fin n) : #{x : Fin n | x < c} = (c : ℕ) := by
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

lemma rd_count_fin (n : ℕ) :
    Fintype.card {g : Fin 4 → Fin n // g 1 < g 0 ∧ g 3 < g 2 ∧ g 2 < g 0} =
      2 * n.choose 3 + 3 * n.choose 4 := by
  rw [← rd_sum]
  have e : {g : Fin 4 → Fin n // g 1 < g 0 ∧ g 3 < g 2 ∧ g 2 < g 0} ≃
      {p : (Fin n × Fin n) × (Fin n × Fin n) //
        p.1.2 < p.1.1 ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1.1} :=
    (tupEquiv (Fin n)).subtypeEquiv (fun f => Iff.rfl)
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h : ∀ b c : Fin n, (∑ e : Fin n, if b < a ∧ e < c ∧ c < a then 1 else 0) =
      (if b < a then 1 else 0) * (if c < a then (c : ℕ) else 0) := by
    intro b c
    by_cases hb : b < a <;> by_cases hc : c < a <;> simp [hb, hc, card_lt_fin]
  simp only [h]
  rw [← Finset.sum_mul_sum]
  congr 1
  simp [card_lt_fin]

lemma rd_count {α : Type*} [Fintype α] (key : α → ℕ) (hk : Function.Injective key)
    (n : ℕ) (hn : Fintype.card α = n) :
    Fintype.card {f : Fin 4 → α //
        key (f 0) < key (f 1) ∧ key (f 2) < key (f 3) ∧ key (f 0) < key (f 2)} =
      2 * n.choose 3 + 3 * n.choose 4 := by
  let _ : LinearOrder α := LinearOrder.lift' (fun a => OrderDual.toDual (key a))
    (fun a b h => hk (OrderDual.toDual.injective h))
  have hlt : ∀ x y : α, x < y ↔ key y < key x := fun x y => Iff.rfl
  let e : Fin n ≃o α := monoEquivOfFin α hn
  rw [← rd_count_fin n]
  refine (Fintype.card_congr
    (Equiv.subtypeEquiv ((Equiv.refl (Fin 4)).arrowCongr e.toEquiv) ?_)).symm
  intro g
  show (g 1 < g 0 ∧ g 3 < g 2 ∧ g 2 < g 0) ↔
    (key (e (g 0)) < key (e (g 1)) ∧ key (e (g 2)) < key (e (g 3)) ∧
      key (e (g 0)) < key (e (g 2)))
  rw [← hlt, ← hlt, ← hlt, e.lt_iff_lt, e.lt_iff_lt, e.lt_iff_lt]

end OMA.Sol237441

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key hkey
  have hLC : ∀ S : OMA.S_mo_237441.Support m d,
      Fintype.card (OMA.S_mo_237441.LocalCircuit d S.val) = d + 2 := by
    intro S
    rw [Fintype.card_of_subtype (S.val.powersetCard (d + 1)) (fun U => Finset.mem_powersetCard),
      Finset.card_powersetCard, S.property, Nat.choose_succ_self_right]
  have hSup : Fintype.card (OMA.S_mo_237441.Support m d) = m.choose (d + 2) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  constructor
  · rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine (Finset.sum_congr rfl (fun S _ => OMA.Sol237441.sq_count d (hLC S))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, hSup, smul_eq_mul]
  · rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine (Finset.sum_congr rfl (fun S _ => OMA.Sol237441.rd_count (fun U => key U.val)
      (fun a b h => Subtype.ext (hkey h)) (d + 2) (hLC S))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, hSup, smul_eq_mul]
