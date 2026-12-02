import OMAStatements.S_mo_376403
import Mathlib

namespace OMA.W290C

open Ordinal Cardinal

noncomputable def acc (e : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => e 0
  | n + 1 => max (acc e n) (e (n + 1))

lemma acc_mono (e : ℕ → Ordinal.{0}) : Monotone (acc e) :=
  monotone_nat_of_le_succ fun n => le_max_left _ _

lemma le_acc (e : ℕ → Ordinal.{0}) (n : ℕ) : e n ≤ acc e n := by
  cases n with
  | zero => exact le_rfl
  | succ _ => exact le_max_right _ _

lemma acc_lt (e : ℕ → Ordinal.{0}) (α : Ordinal.{0}) (h : ∀ n, e n < α) (n : ℕ) :
    acc e n < α := by
  induction n with
  | zero => exact h 0
  | succ _ ih => exact max_lt ih (h _)

open Classical in
noncomputable def F (a : ℕ → Ordinal.{0}) (β : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ n, β ≤ a n then (if Nat.find h = 0 then 0 else a (Nat.find h - 1)) else 0

lemma F_eq (a : ℕ → Ordinal.{0}) (β : Ordinal.{0}) (h : ∃ n, β ≤ a n) :
    F a β = (if Nat.find h = 0 then 0 else a (Nat.find h - 1)) := by
  unfold F
  rw [dif_pos h]

end OMA.W290C

open Ordinal Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_376403.main := by
  intro α hlim hcard
  have hpos : 0 < α := hlim.pos
  have hc : (Set.Iio α).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal]
    exact Cardinal.lift_le_aleph0.2 hcard
  obtain ⟨e, he⟩ := hc.exists_eq_range ⟨0, hpos⟩
  have heα : ∀ n, e n < α := fun n => by
    have : e n ∈ Set.Iio α := by rw [he]; exact ⟨n, rfl⟩
    exact this
  set a := OMA.W290C.acc e with ha_def
  have amono : Monotone a := OMA.W290C.acc_mono e
  have aα : ∀ n, a n < α := OMA.W290C.acc_lt e α heα
  have cof : ∀ δ < α, ∃ n, δ ≤ a n := by
    intro δ hδ
    have : δ ∈ Set.range e := by rw [← he]; exact hδ
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, OMA.W290C.le_acc e n⟩
  refine ⟨OMA.W290C.F a, ?_, ?_, ?_, ?_⟩
  · intro β _
    unfold OMA.W290C.F
    split_ifs
    · exact hpos
    · exact aα _
    · exact hpos
  · intro β hβ0 hβα
    have h := cof β hβα
    rw [OMA.W290C.F_eq a β h]
    split_ifs with hN
    · exact hβ0
    · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
      exact lt_of_not_ge this
  · intro β γ hβγ hγα
    have hγ := cof γ hγα
    have hβ : ∃ n, β ≤ a n := ⟨Nat.find hγ, hβγ.trans (Nat.find_spec hγ)⟩
    have hle : Nat.find hβ ≤ Nat.find hγ := Nat.find_min' hβ (hβγ.trans (Nat.find_spec hγ))
    rw [OMA.W290C.F_eq a β hβ, OMA.W290C.F_eq a γ hγ]
    split_ifs with h1 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact amono (by omega)
  · intro δ hδ
    obtain ⟨k, hk⟩ := cof δ hδ
    have hsα : Order.succ (a k) < α := hlim.succ_lt (aα k)
    refine ⟨Order.succ (a k), hsα, ?_⟩
    have h := cof _ hsα
    rw [OMA.W290C.F_eq a _ h]
    have hspec := Nat.find_spec h
    have hk' : k < Nat.find h := by
      by_contra hcon
      rw [not_lt] at hcon
      have := amono hcon
      have := Order.lt_succ (a k)
      exact absurd (lt_of_lt_of_le this (hspec.trans (amono hcon))) (lt_irrefl _)
    rw [if_neg (by omega)]
    exact hk.trans (amono (by omega))
