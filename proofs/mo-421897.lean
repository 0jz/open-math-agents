import OMAStatements.S_mo_421897
import Mathlib

namespace OMA.W273_421897
open Finset OMA.S_mo_421897

open Classical in
theorem key (n k r : ℕ) : coverCount n k r =
    (((univ : Finset (Equiv.Perm (Fin n))).powersetCard r).filter (fun S => covers k S)).card := by
  classical
  unfold coverCount
  have h1 : ∀ T : Finset (Fin n × Fin n), (((avoiding k T).card.choose r : ℕ) : ℤ) =
      ∑ S ∈ (univ : Finset (Equiv.Perm (Fin n))).powersetCard r,
        (if S ⊆ avoiding k T then (1 : ℤ) else 0) := by
    intro T
    rw [Finset.sum_boole, ← Finset.card_powersetCard]
    congr 2
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro S _
  set B := (pairs n).filter (fun ab => ∀ p ∈ S, k < gap p ab.1 ab.2) with hB
  have h2 : ∑ T ∈ (pairs n).powerset, (-1 : ℤ) ^ T.card * (if S ⊆ avoiding k T then 1 else 0)
      = ∑ T ∈ B.powerset, (-1 : ℤ) ^ T.card := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, hB, avoiding, Finset.subset_iff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hT, hS⟩ ab hab
      exact ⟨hT hab, fun p hp => hS hp ab hab⟩
    · intro h
      exact ⟨fun ab hab => (h hab).1, fun p hp ab hab => (h hab).2 p hp⟩
  rw [h2, Finset.sum_powerset_neg_one_pow_card]
  have h3 : B = ∅ ↔ covers k S := by
    rw [hB, Finset.filter_eq_empty_iff]
    unfold covers
    constructor
    · intro h ab hab
      have := h hab
      push Not at this
      obtain ⟨p, hp, hle⟩ := this
      exact ⟨p, hp, hle⟩
    · intro h ab hab hall
      obtain ⟨p, hp, hle⟩ := h ab hab
      exact absurd (hall p hp) (not_lt.mpr hle)
  by_cases hc : covers k S
  · rw [if_pos (h3.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (h3.mp h)), if_neg hc]

end OMA.W273_421897

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_421897.main := by
  intro n k r
  rw [OMA.W273_421897.key]
  constructor
  · intro h
    have h' : 0 < (((Finset.univ : Finset (Equiv.Perm (Fin n))).powersetCard r).filter
        (fun S => OMA.S_mo_421897.covers k S)).card := by exact_mod_cast h
    obtain ⟨S, hS⟩ := Finset.card_pos.mp h'
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact ⟨S, hS.1.2, hS.2⟩
  · rintro ⟨S, hS, hc⟩
    have : 0 < (((Finset.univ : Finset (Equiv.Perm (Fin n))).powersetCard r).filter
        (fun S => OMA.S_mo_421897.covers k S)).card :=
      Finset.card_pos.mpr ⟨S, by
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hS⟩, hc⟩⟩
    exact_mod_cast this

