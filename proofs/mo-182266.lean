import OMAStatements.S_mo_182266

open Finset OMA.S_mo_182266

namespace OMA

def cyclicChanges {v : ℕ} [NeZero v] (D : Finset (ZMod v)) : Finset (ZMod v) :=
  univ.filter (fun x => ¬ (x ∈ D ↔ x + 1 ∈ D))

lemma cyclicChanges_card {v n : ℕ} [NeZero v] (D : Finset (ZMod v))
    (hn : n ≤ D.card) (h : differenceCount D 1 = D.card - n) :
    (cyclicChanges D).card = 2 * n := by
  classical
  let T : Finset (ZMod v) := univ.filter (fun x => x + 1 ∈ D)
  have hT : T.card = D.card := by
    apply card_bij (fun x _ => x + 1)
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro x hx y hy he
      exact add_right_cancel he
    · intro y hy
      exact ⟨y-1, by simp [T, hy], by simp⟩
  have hCommon : T.filter (fun x => x ∈ D) = D.filter (fun x => x + 1 ∈ D) := by
    ext x
    simp [T, and_comm]
  have hleft := card_filter_add_card_filter_not (s := D) (fun x => x + 1 ∈ D)
  have hright := card_filter_add_card_filter_not (s := T) (fun x => x ∈ D)
  change (D.filter (fun x => x + 1 ∈ D)).card = D.card - n at h
  rw [hCommon, hT, h] at hright
  rw [h] at hleft
  have ha : (cyclicChanges D).filter (fun x => x ∈ D) = D.filter (fun x => x + 1 ∉ D) := by
    ext x
    simp only [cyclicChanges, mem_filter, mem_univ, true_and]
    tauto
  have hb : (cyclicChanges D).filter (fun x => x ∉ D) = T.filter (fun x => x ∉ D) := by
    ext x
    simp only [cyclicChanges, T, mem_filter, mem_univ, true_and]
    tauto
  have ht := card_filter_add_card_filter_not (s := cyclicChanges D) (fun x => x ∈ D)
  rw [ha, hb] at ht
  omega

lemma cyclicChanges_injective {v : ℕ} [NeZero v] :
    Function.Injective (fun D : Finset (ZMod v) => (decide ((0 : ZMod v) ∈ D), cyclicChanges D)) := by
  intro D E h
  have hbit := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  change cyclicChanges D = cyclicChanges E at ht
  have hall (j : ℕ) : (j : ZMod v) ∈ D ↔ (j : ZMod v) ∈ E := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero]
      simpa only [decide_eq_decide] using hbit
    | succ j ih =>
      simp only [Nat.cast_succ]
      have he := Finset.ext_iff.mp ht (j : ZMod v)
      simp only [cyclicChanges, mem_filter, mem_univ, true_and] at he
      tauto
  ext x
  simpa only [ZMod.natCast_zmod_val] using hall x.val

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_182266.main := by
  classical
  intro v n inst
  by_cases hv : v = 1
  · rw [if_pos hv]
    unfold ofOrder
    refine (card_filter_le _ _).trans ?_
    subst v
    simp [Fintype.card_finset]
  rw [if_neg hv]
  have hOne : (1 : ZMod v) ≠ 0 := by
    intro he
    have he' : (↑(1 : ℕ) : ZMod v) = 0 := by simpa only [Nat.cast_one] using he
    have hh := congrArg (fun x : ZMod v => x.val) he'
    change (↑(1 : ℕ) : ZMod v).val = (0 : ZMod v).val at hh
    have hp := NeZero.pos v
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hh
    omega
  let B := (univ : Finset Bool) ×ˢ (univ : Finset (ZMod v)).powersetCard (2 * n)
  have hB : B.card = 2 * v.choose (2 * n) := by
    simp [B, card_powersetCard, ZMod.card]
  rw [← hB]
  apply card_le_card_of_injOn (fun D : Finset (ZMod v) => (decide ((0 : ZMod v) ∈ D), cyclicChanges D))
  · intro D hD
    have hD' := (mem_filter.mp hD).2
    exact mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr
      ⟨subset_univ _, cyclicChanges_card D hD'.1 (hD'.2 1 hOne)⟩⟩
  · exact cyclicChanges_injective.injOn