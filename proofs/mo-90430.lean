import OMAStatements.S_mo_90430
import Mathlib

namespace OMA.W222
open OMA.S_mo_90430

theorem perm_of_inj {n : ℕ} (L : Matrix (Fin n) (Fin n) ℕ) (f : Fin n → Fin n)
    (hf : ∀ i j, L i j = if j = f i then 1 else 0) (S : Finset (Fin n))
    (hmap : ∀ i ∈ S, f i ∈ S) (hinj : Set.InjOn f (S : Set (Fin n))) : IsPermMinor L S := by
  let g : S → S := fun i => ⟨f i.1, hmap i.1 i.2⟩
  have hg : Function.Injective g := by
    intro a b hab
    have : f a.1 = f b.1 := congrArg Subtype.val hab
    exact Subtype.ext (hinj a.2 b.2 this)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_⟩
  intro i j
  rw [hf]
  have : ((j : Fin n) = f i) ↔ j = Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg) i := by
    constructor
    · intro h; exact Subtype.ext h
    · intro h; exact congrArg Subtype.val h
  simp only [this]

theorem sub_periodic {n : ℕ} (L : Matrix (Fin n) (Fin n) ℕ) (f : Fin n → Fin n)
    (hf : ∀ i j, L i j = if j = f i then 1 else 0) (S : Finset (Fin n))
    (h : IsPermMinor L S) : ∀ x ∈ S, x ∈ Function.periodicPts f := by
  obtain ⟨σ, hσ⟩ := h
  have h1 : ∀ i : S, ((σ i : S) : Fin n) = f i := by
    intro i
    have h2 := hσ i (σ i)
    rw [hf] at h2
    by_contra hne
    simp [hne] at h2
  have h3 : ∀ (k : ℕ) (i : S), (((σ ^ k) i : S) : Fin n) = f^[k] i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ, Equiv.Perm.mul_apply, ih, h1, Function.iterate_succ_apply]
  intro x hx
  refine Function.mk_mem_periodicPts (orderOf_pos σ) ?_
  have := h3 (orderOf σ) ⟨x, hx⟩
  rw [pow_orderOf_eq_one] at this
  exact this.symm

theorem exists_periodic {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n) :
    ∃ x, x ∈ Function.periodicPts f := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] (⟨0, hn⟩ : Fin n))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  refine ⟨f^[a] ⟨0, hn⟩, Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) ?_⟩
  show f^[b - a] (f^[a] ⟨0, hn⟩) = f^[a] ⟨0, hn⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
  exact he.symm

theorem aux :
    ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℕ), 0 < n →
      (∀ i j, L i j = 0 ∨ L i j = 1) → (∀ i, ∑ j, L i j = 1) →
        ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧ ∃! S : Finset (Fin n), S.card = r ∧ IsPermMinor L S := by
  classical
  intro n L hn h01 hsum
  have hex : ∀ i, ∃ j, L i j = 1 ∧ ∀ j', j' ≠ j → L i j' = 0 := by
    intro i
    have h1 : ∃ j, L i j ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have := hsum i
      simp [hcon] at this
    obtain ⟨j, hj⟩ := h1
    have hj1 : L i j = 1 := (h01 i j).resolve_left hj
    refine ⟨j, hj1, ?_⟩
    intro j' hne
    by_contra hj'
    have hj'1 : L i j' = 1 := (h01 i j').resolve_left hj'
    have h2 : ∑ k ∈ ({j, j'} : Finset (Fin n)), L i k ≤ ∑ k, L i k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair (Ne.symm hne), hj1, hj'1, hsum i] at h2
    omega
  choose f hf1 hf0 using hex
  have hf : ∀ i j, L i j = if j = f i then 1 else 0 := by
    intro i j
    by_cases h : j = f i
    · rw [if_pos h, h]; exact hf1 i
    · rw [if_neg h]; exact hf0 i j h
  let P : Finset (Fin n) := Finset.univ.filter (fun x => x ∈ Function.periodicPts f)
  have hP : ∀ x, x ∈ P ↔ x ∈ Function.periodicPts f := by
    intro x; simp [P]
  have hbij := Function.bijOn_periodicPts f
  have hPperm : IsPermMinor L P := by
    apply perm_of_inj L f hf P
    · intro i hi
      rw [hP] at hi ⊢
      exact hbij.mapsTo hi
    · intro a ha b hb hab
      exact hbij.injOn ((hP a).mp ha) ((hP b).mp hb) hab
  obtain ⟨x0, hx0⟩ := exists_periodic hn f
  refine ⟨P.card, ?_, ?_, P, ⟨rfl, hPperm⟩, ?_⟩
  · exact Finset.card_pos.mpr ⟨x0, (hP x0).mpr hx0⟩
  · simpa using Finset.card_le_univ P
  · rintro S ⟨hc, hS⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact (hP x).mpr (sub_periodic L f hf S hS x hx)
    · exact hc.ge

end OMA.W222

theorem OMA.solution : type_of% @OMA.S_mo_90430.main := OMA.W222.aux
