import OMAStatements.S_mo_221963
import Mathlib

namespace OMA.W252
open OMA.S_mo_221963

def Good (d : ℕ) (a : Finset (Finset ℕ)) : Prop :=
  (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d

def Q (c n d j : ℕ) : Prop :=
  ∃ a : Finset (Finset ℕ), a ⊆ blocks c n ∧ a.card = j ∧ Good d a

theorem conf_iff (c n d : ℕ) (a : Finset (Finset ℕ)) (ha : a ⊆ blocks c n) :
    (∀ e ∈ conflicts c n d, ¬ e ⊆ a) ↔ Good d a := by
  classical
  constructor
  · intro h s hs t ht hst
    by_contra hlt
    have hlt := not_le.mp hlt
    refine h {s, t} ?_ ?_
    · unfold conflicts
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, Finset.card_pair hst⟩, s, by simp, t, by simp, hst, hlt⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha hs
      · rw [Finset.mem_singleton.mp hx]; exact ha ht
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs
      · rw [Finset.mem_singleton.mp hx]; exact ht
  · intro h e he hea
    unfold conflicts at he
    rw [Finset.mem_filter] at he
    obtain ⟨-, s, hs, t, ht, hst, hlt⟩ := he
    have := h (hea hs) (hea ht) hst
    omega

open Classical in
theorem coef_eq (c n d j : ℕ) : coefficient c n d j =
    ((((blocks c n).powersetCard j).filter (fun a => Good d a)).card : ℤ) := by
  classical
  have hU : ∀ E ∈ (conflicts c n d).powerset, E.biUnion id ⊆ blocks c n := by
    intro E hE x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨e, he, hxe⟩ := hx
    have he' := Finset.mem_powerset.mp hE he
    unfold conflicts at he'
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he').1).1 hxe
  have h1 : coefficient c n d j = ∑ E ∈ (conflicts c n d).powerset,
      (-1 : ℤ) ^ E.card * ∑ a ∈ (blocks c n).powersetCard j,
        (if E.biUnion id ⊆ a then (1 : ℤ) else 0) := by
    unfold coefficient
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases ht : (E.biUnion id).card ≤ j
    · simp only [ht, if_true]
      rw [Finset.card_filter_powersetCard_subset _ _ _ (hU E hE) ht]
    · simp only [ht, if_false]
      have : ((blocks c n).powersetCard j).filter (fun a => E.biUnion id ⊆ a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha hsub
        have := Finset.card_le_card hsub
        rw [(Finset.mem_powersetCard.mp ha).2] at this
        exact ht this
      rw [this]; simp
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have h2 : ∑ E ∈ (conflicts c n d).powerset,
      (-1 : ℤ) ^ E.card * (if E.biUnion id ⊆ a then (1 : ℤ) else 0) =
      ∑ E ∈ ((conflicts c n d).filter (fun e => e ⊆ a)).powerset, (-1 : ℤ) ^ E.card := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨h, h'⟩ e he
      exact ⟨h he, fun x hx => h' ⟨e, he, hx⟩⟩
    · intro h
      refine ⟨fun e he => (h he).1, ?_⟩
      rintro x ⟨e, he, hx⟩
      exact (h he).2 hx
  rw [h2, Finset.sum_powerset_neg_one_pow_card]
  have h3 : ((conflicts c n d).filter (fun e => e ⊆ a)) = ∅ ↔ Good d a := by
    rw [Finset.filter_eq_empty_iff]
    exact conf_iff c n d a (Finset.mem_powersetCard.mp ha).1
  by_cases hg : Good d a
  · rw [if_pos (h3.mpr hg), if_pos hg]
  · rw [if_neg (fun h => hg (h3.mp h)), if_neg hg]

theorem coef_pos (c n d j : ℕ) : 0 < coefficient c n d j ↔ Q c n d j := by
  classical
  rw [coef_eq]
  rw [Int.natCast_pos, Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ha
    exact ⟨a, ha.1.1, ha.1.2, ha.2⟩
  · rintro ⟨a, h1, h2, h3⟩
    exact ⟨a, by rw [Finset.mem_filter, Finset.mem_powersetCard]; exact ⟨⟨h1, h2⟩, h3⟩⟩

open Classical in
theorem ext_eq (c n d : ℕ) : extremum c n d =
    ((blocks c n).powerset.filter (fun a => Good d a)).sup Finset.card := by
  classical
  unfold extremum Good
  congr

theorem Q_iff (c n d j : ℕ) : Q c n d j ↔ j ≤ extremum c n d := by
  classical
  rw [ext_eq]
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    rw [← h2]
    exact Finset.le_sup (f := Finset.card)
      (by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨h1, h3⟩)
  · intro h
    have hne : ((blocks c n).powerset.filter (fun a => Good d a)).Nonempty :=
      ⟨∅, by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.empty_subset _, by simp [Good]⟩⟩
    obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    rw [hsup] at h
    rw [Finset.mem_filter, Finset.mem_powerset] at ha
    obtain ⟨b, hb, hbc⟩ := Finset.exists_subset_card_eq h
    exact ⟨b, hb.trans ha.1, hbc, Set.Pairwise.mono (by exact_mod_cast hb) ha.2⟩

theorem ext_le (c n d : ℕ) : extremum c n d ≤ (blocks c n).card := by
  classical
  rw [ext_eq]
  refine Finset.sup_le fun a ha => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at ha
  exact Finset.card_le_card ha.1

theorem Q_mono {c n d d' j : ℕ} (h : d ≤ d') (hq : Q c n d j) : Q c n d' j := by
  obtain ⟨a, h1, h2, h3⟩ := hq
  exact ⟨a, h1, h2, fun s hs t ht hst => (h3 hs ht hst).trans h⟩

theorem Q_sat {c n d j : ℕ} (hq : Q c n d j) : Q c n (min d c) j := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := hq
  refine ⟨a, h1, h2, fun s hs t ht hst => le_min (h3 hs ht hst) ?_⟩
  have hs' := h1 hs
  unfold blocks at hs'
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hs'
  rw [← hs'.1.2]
  exact Finset.card_le_card Finset.inter_subset_left

theorem fo_le (n d : ℕ) (hd : d ≤ primeCount n)
    (h : 0 < coefficient (primeCount n) n d (primeCount n + 1)) : firstOverlap n ≤ d := by
  classical
  unfold firstOverlap
  apply Finset.min'_le
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  exact Or.inr ⟨by omega, h⟩

theorem fo_spec (n : ℕ) (h : firstOverlap n ≤ primeCount n) :
    0 < coefficient (primeCount n) n (firstOverlap n) (primeCount n + 1) := by
  classical
  have hm : firstOverlap n ∈ insert (primeCount n + 1) ((Finset.range (primeCount n + 1)).filter
      fun d => 0 < coefficient (primeCount n) n d (primeCount n + 1)) := by
    unfold firstOverlap
    exact Finset.min'_mem _ _
  rw [Finset.mem_insert, Finset.mem_filter] at hm
  rcases hm with hm | hm
  · omega
  · exact hm.2

end OMA.W252

open OMA.S_mo_221963 in
theorem OMA.solution : type_of% @OMA.S_mo_221963.main := by
  constructor
  · intro c n d
    have h : ((Finset.Icc 1 (blocks c n).card).filter fun j => 0 < coefficient c n d j) =
        Finset.Icc 1 (extremum c n d) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, OMA.W252.coef_pos, OMA.W252.Q_iff]
      have := OMA.W252.ext_le c n d
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans this⟩, h3⟩
    rw [h, Nat.card_Icc]
    omega
  · intro n k hk
    rw [← Nat.succ_le_iff, ← OMA.W252.Q_iff]
    constructor
    · intro hq
      have hq' := OMA.W252.Q_sat hq
      have hle := OMA.W252.fo_le n _ (min_le_right _ _) ((OMA.W252.coef_pos _ _ _ _).mpr hq')
      refine ⟨hle.trans (min_le_right _ _), ?_⟩
      have h1 : (firstOverlap n : ℝ) ≤ (⌊(primeCount n : ℝ) / k⌋₊ : ℝ) := by
        exact_mod_cast hle.trans (min_le_left _ _)
      have h2 : (⌊(primeCount n : ℝ) / k⌋₊ : ℝ) ≤ (primeCount n : ℝ) / k :=
        Nat.floor_le (by positivity)
      exact (le_div_iff₀ hk).mp (h1.trans h2)
    · rintro ⟨h1, h2⟩
      have hq := (OMA.W252.coef_pos _ _ _ _).mp (OMA.W252.fo_spec n h1)
      refine OMA.W252.Q_mono ?_ hq
      apply Nat.le_floor
      exact (le_div_iff₀ hk).mpr h2
