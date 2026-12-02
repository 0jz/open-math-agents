import OMAStatements.S_mo_92517
import Mathlib

namespace OMA.W238

/-- topology on `V ⊕ (V × V × ℕ)`: the sequence `(a,b,n)` converges to `a` and `b` when adjacent -/
abbrev top92 {V : Type} (H : SimpleGraph V) : TopologicalSpace (V ⊕ (V × V × ℕ)) where
  IsOpen U := ∀ a b, H.Adj a b → Sum.inl a ∈ U →
    ∀ᶠ n in Filter.atTop, Sum.inr (a, b, n) ∈ U ∧ Sum.inr (b, a, n) ∈ U
  isOpen_univ := by intro a b _ _; simp
  isOpen_inter := by
    intro s t hs ht a b hab hmem
    filter_upwards [hs a b hab hmem.1, ht a b hab hmem.2] with n h1 h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  isOpen_sUnion := by
    intro S hS a b hab hmem
    obtain ⟨t, htS, hat⟩ := hmem
    filter_upwards [hS t htS a b hab hat] with n h1
    exact ⟨⟨t, htS, h1.1⟩, ⟨t, htS, h1.2⟩⟩

theorem aux92 (V : Type) (H : SimpleGraph V) :
    ∃ (X : Type) (_ : TopologicalSpace X) (ι : V → X),
      Function.Injective ι ∧ (∀ u v, (OMA.S_mo_92517.nonSepGraph X).Adj (ι u) (ι v) ↔ H.Adj u v) ∧
      ∀ x, x ∉ Set.range ι → ∀ y, ¬ (OMA.S_mo_92517.nonSepGraph X).Adj x y := by
  refine ⟨V ⊕ (V × V × ℕ), top92 H, Sum.inl, Sum.inl_injective, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨hne, hsep⟩
      by_contra hadj
      apply hsep
      have huv : u ≠ v := fun h => hne (by rw [h])
      refine ⟨{x | x = Sum.inl u ∨ ∃ a b n, x = Sum.inr (a, b, n) ∧ H.Adj a b ∧ (a = u ∨ b = u)},
        {x | x = Sum.inl v ∨ ∃ a b n, x = Sum.inr (a, b, n) ∧ H.Adj a b ∧ (a = v ∨ b = v)},
        ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab hmem
        rcases hmem with h | ⟨_, _, _, h, _⟩
        · have : a = u := Sum.inl_injective h
          subst this
          exact Filter.Eventually.of_forall fun n =>
            ⟨Or.inr ⟨a, b, n, rfl, hab, Or.inl rfl⟩, Or.inr ⟨b, a, n, rfl, hab.symm, Or.inr rfl⟩⟩
        · cases h
      · intro a b hab hmem
        rcases hmem with h | ⟨_, _, _, h, _⟩
        · have : a = v := Sum.inl_injective h
          subst this
          exact Filter.Eventually.of_forall fun n =>
            ⟨Or.inr ⟨a, b, n, rfl, hab, Or.inl rfl⟩, Or.inr ⟨b, a, n, rfl, hab.symm, Or.inr rfl⟩⟩
        · cases h
      · intro x hx; rw [Set.mem_singleton_iff] at hx; exact Or.inl hx
      · intro x hx; rw [Set.mem_singleton_iff] at hx; exact Or.inl hx
      · rw [Set.disjoint_left]
        intro x hx hx'
        rcases hx with h | ⟨a, b, n, h, hab, hu⟩
        · rcases hx' with h' | ⟨_, _, _, h', _⟩
          · exact huv (Sum.inl_injective (h.symm.trans h'))
          · rw [h] at h'; cases h'
        · rcases hx' with h' | ⟨a', b', n', h', hab', hv⟩
          · rw [h] at h'; cases h'
          · rw [h] at h'
            simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
            obtain ⟨rfl, rfl, rfl⟩ := h'
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact huv rfl
            · exact hadj hab
            · exact hadj hab.symm
            · exact huv rfl
    · intro hadj
      refine ⟨fun h => H.ne_of_adj hadj (Sum.inl_injective h), ?_⟩
      rintro ⟨U, W, hU, hW, huU, hvW, hdisj⟩
      have h1 := hU u v hadj (huU rfl)
      have h2 := hW v u hadj.symm (hvW rfl)
      obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
      exact Set.disjoint_left.mp hdisj hn1.1 hn2.2
  · intro x hx y hadj
    obtain ⟨hne, hsep⟩ := hadj
    apply hsep
    rcases x with a | p
    · exact (hx ⟨a, rfl⟩).elim
    · refine ⟨{Sum.inr p}, {x | x ≠ Sum.inr p}, ?_, ?_, subset_rfl, ?_, ?_⟩
      · intro a b _ hmem
        rw [Set.mem_singleton_iff] at hmem
        cases hmem
      · intro a b _ _
        obtain ⟨p1, p2, p3⟩ := p
        filter_upwards [Filter.eventually_gt_atTop p3] with n hn
        constructor
        · intro h
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          omega
        · intro h
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          omega
      · intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]; exact fun h => hne h.symm
      · rw [Set.disjoint_left]
        intro z hz hz'
        exact hz' hz

end OMA.W238

theorem OMA.solution : type_of% @OMA.S_mo_92517.main := OMA.W238.aux92
