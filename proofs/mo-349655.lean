import OMAStatements.S_mo_349655
import Mathlib

namespace OMA.W239

open Cardinal Ordinal

universe u

theorem lt_aleph_omega {c : Cardinal.{u}} (h : c < ℵ_ ω) : ∃ n : ℕ, c ≤ ℵ_ (n : Ordinal.{u}) := by
  by_contra hcon
  push Not at hcon
  have h2 : ℵ_ (ω : Ordinal.{u}) ≤ c := by
    rw [aleph_limit isSuccLimit_omega0]
    refine ciSup_le' fun a => ?_
    obtain ⟨n, hn⟩ := lt_omega0.1 a.2
    rw [hn]
    exact (hcon n).le
  exact absurd h (not_lt.2 h2)

theorem aux.{v} : ¬ (∀ κ α β : Cardinal.{v}, ℵ₀ ≤ κ → 2 < α → 2 < β → α ≤ κ → β ≤ κ →
    ∃ H : Hypergraph κ.out, H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, Cardinal.mk e = β) ∧
      IsLeast {γ : Cardinal.{v} | ∃ c : H.vertexSet → γ.out, OMA.S_mo_349655.IsColoring H c} α) := by
  classical
  intro h
  have h2lt : (2 : Cardinal.{v}) < ℵ₀ := Cardinal.natCast_lt_aleph0
  obtain ⟨H, hV, hE, hL⟩ := h (ℵ_ ω) (ℵ_ 1) (ℵ_ ω) (aleph0_le_aleph _)
    (h2lt.trans_le (aleph0_le_aleph _)) (h2lt.trans_le (aleph0_le_aleph _))
    (aleph_le_aleph.2 (one_lt_omega0.le)) le_rfl
  have hcard : Cardinal.mk (ℵ_ (ω : Ordinal.{v})).out = ℵ_ ω := Cardinal.mk_out _
  obtain ⟨r, hwo, hr⟩ := Cardinal.exists_ord_eq (ℵ_ (ω : Ordinal.{v})).out
  have hx : ∀ x : (ℵ_ (ω : Ordinal.{v})).out, ∃ n : ℕ, (typein r x).card ≤ ℵ_ (n : Ordinal.{v}) := by
    intro x
    apply lt_aleph_omega
    have := card_typein_lt (r := r) x hr
    rwa [hcard] at this
  let f : (ℵ_ (ω : Ordinal.{v})).out → ℕ := fun x => Nat.find (hx x)
  have hf : ∀ x : (ℵ_ (ω : Ordinal.{v})).out, (typein r x).card ≤ ℵ_ ((f x : ℕ) : Ordinal.{v}) := fun x => Nat.find_spec (hx x)
  have hinf : Infinite (ℵ₀ : Cardinal.{v}).out := by
    rw [Cardinal.infinite_iff, Cardinal.mk_out]
  let ι := Infinite.natEmbedding (ℵ₀ : Cardinal.{v}).out
  have hmem : (ℵ₀ : Cardinal.{v}) ∈ {γ : Cardinal.{v} | ∃ c : H.vertexSet → γ.out,
      OMA.S_mo_349655.IsColoring H c} := by
    refine ⟨fun v => ι (f v.val), ?_⟩
    intro e he _
    have hec : Cardinal.mk e = ℵ_ ω := hE e he
    by_contra hcon
    push Not at hcon
    have hne : e.Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hec]
      exact (aleph_pos _).ne'
    obtain ⟨x0, hx0⟩ := hne
    have hall : ∀ x ∈ e, f x = f x0 := by
      intro x hxe
      have := hcon ⟨x, by rw [hV]; trivial⟩ ⟨x0, by rw [hV]; trivial⟩ hxe hx0
      exact ι.injective this
    have hlt : (ℵ_ ((f x0 : ℕ) + 1 : Ordinal.{v})).ord < type r := by
      rw [← hr, hcard, Cardinal.ord_lt_ord, aleph_lt_aleph]
      have := natCast_lt_omega0 (f x0 + 1)
      simpa using this
    obtain ⟨y, hy⟩ := typein_surj r hlt
    have hsub : e ⊆ {x | r x y} := by
      intro x hxe
      have h1 := hf x
      rw [hall x hxe] at h1
      have h3 : typein r x < typein r y := by
        rw [hy, Cardinal.lt_ord]
        refine lt_of_le_of_lt h1 (aleph_lt_aleph.2 ?_)
        exact lt_add_one _
      exact (typein_lt_typein r).1 h3
    have h4 : Cardinal.mk e ≤ Cardinal.mk {x | r x y} := Cardinal.mk_le_mk_of_subset hsub
    have h5 : Cardinal.mk {x | r x y} = (typein r y).card := rfl
    rw [h5, hy, Cardinal.card_ord, hec, aleph_le_aleph] at h4
    have := natCast_lt_omega0 (f x0 + 1)
    have h6 : ((f x0 : ℕ) + 1 : Ordinal.{v}) < ω := by simpa using this
    exact absurd h4 (not_le.2 h6)
  have := hL.2 hmem
  rw [aleph_one_le_iff] at this
  exact absurd this (lt_irrefl _)

end OMA.W239

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349655.main) := OMA.W239.aux
