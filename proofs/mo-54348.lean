import OMAStatements.S_mo_54348
import Mathlib

namespace W228A

def collSetoid {X : Type} (F : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ F ∧ y ∈ F)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1⟩
    · rintro x y z (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨h1', h2'⟩
      · subst h'; exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2'⟩

theorem mk_eq_iff {X : Type} (F : Set X) (x y : X) :
    (Quotient.mk (collSetoid F) x = Quotient.mk (collSetoid F) y) ↔
      (x = y ∨ (x ∈ F ∧ y ∈ F)) :=
  Quotient.eq (r := collSetoid F)

theorem sat {X : Type} (F : Set X) (S : Set X)
    (h : ∀ x y, x ∈ F → y ∈ F → x ∈ S → y ∈ S) :
    Quotient.mk (collSetoid F) ⁻¹' (Quotient.mk (collSetoid F) '' S) = S := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases (mk_eq_iff F x y).1 hxy with h' | ⟨h1, h2⟩
    · exact h' ▸ hx
    · exact h x y h1 h2 hx
  · intro hy
    exact ⟨y, hy, rfl⟩

theorem core {X : Type} [TopologicalSpace X] [NormalSpace X] (F : Set X) (hF : IsClosed F)
    (A B : Set (Quotient (collSetoid F))) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hFB : ∀ x ∈ F, Quotient.mk (collSetoid F) x ∉ B) :
    SeparatedNhds A B := by
  set π := Quotient.mk (collSetoid F) with hπ
  have hq : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  have hA' : IsClosed (π ⁻¹' A ∪ F) := (hA.preimage hq.continuous).union hF
  have hB' : IsClosed (π ⁻¹' B) := hB.preimage hq.continuous
  have hd : Disjoint (π ⁻¹' A ∪ F) (π ⁻¹' B) := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hx'
    · exact Set.disjoint_left.1 hAB hx hx'
    · exact hFB x hx hx'
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA' hB' hd
  have hFU : F ⊆ U := fun x hx => hAU (Or.inr hx)
  have sU : π ⁻¹' (π '' U) = U := sat F U (fun x y _ hy _ => hFU hy)
  have sV : π ⁻¹' (π '' V) = V := sat F V (fun x y hx _ hxV =>
    absurd hxV (Set.disjoint_left.1 hUV (hFU hx)))
  refine ⟨π '' U, π '' V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hq.isOpen_preimage, sU]; exact hU
  · rw [← hq.isOpen_preimage, sV]; exact hV
  · intro a ha
    obtain ⟨x, rfl⟩ := hq.surjective a
    exact ⟨x, hAU (Or.inl ha), rfl⟩
  · intro a ha
    obtain ⟨x, rfl⟩ := hq.surjective a
    exact ⟨x, hBV ha, rfl⟩
  · rw [Set.disjoint_left]
    rintro a ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    rcases (mk_eq_iff F v u).1 hvu with h' | ⟨h1, h2⟩
    · subst h'; exact Set.disjoint_left.1 hUV hu hv
    · exact Set.disjoint_left.1 hUV (hFU h1) hv

theorem collT4 {X : Type} [TopologicalSpace X] [T4Space X] (F : Set X) (hF : IsClosed F) :
    T4Space (Quotient (collSetoid F)) := by
  have hq : Topology.IsQuotientMap (Quotient.mk (collSetoid F)) :=
    isQuotientMap_quotient_mk'
  haveI : T1Space (Quotient (collSetoid F)) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨x, rfl⟩ := hq.surjective a
    rw [← hq.isClosed_preimage]
    by_cases hx : x ∈ F
    · have : Quotient.mk (collSetoid F) ⁻¹' {Quotient.mk (collSetoid F) x} = {x} ∪ F := by
        ext y
        rw [Set.mem_preimage, Set.mem_singleton_iff, mk_eq_iff, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨h, hx⟩
      rw [this]; exact isClosed_singleton.union hF
    · have : Quotient.mk (collSetoid F) ⁻¹' {Quotient.mk (collSetoid F) x} = {x} := by
        ext y
        rw [Set.mem_preimage, Set.mem_singleton_iff, mk_eq_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact h
          · exact absurd h hx
        · intro h; exact Or.inl h
      rw [this]; exact isClosed_singleton
  haveI : NormalSpace (Quotient (collSetoid F)) := by
    refine ⟨fun A B hA hB hAB => ?_⟩
    by_cases h : ∀ x ∈ F, Quotient.mk (collSetoid F) x ∉ B
    · exact core F hF A B hA hB hAB h
    · push_neg at h
      obtain ⟨x, hxF, hxB⟩ := h
      refine (core F hF B A hB hA hAB.symm ?_).symm
      intro y hy hyA
      have : Quotient.mk (collSetoid F) y = Quotient.mk (collSetoid F) x :=
        (mk_eq_iff F y x).2 (Or.inr ⟨hy, hxF⟩)
      exact Set.disjoint_left.1 hAB hyA (this ▸ hxB)
  exact {}

end W228A

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_54348.main := by
  intro X _ _ hX
  classical
  rw [isCompact_iff_finite_subcover] at hX
  push_neg at hX
  obtain ⟨ι, U, hUo, hUc, hfin⟩ := hX
  refine ⟨ι, fun i => Quotient (W228A.collSetoid (U i)ᶜ), fun i => inferInstance,
    fun i => W228A.collT4 _ (hUo i).isClosed_compl,
    fun i x => Quotient.mk (W228A.collSetoid (U i)ᶜ) x, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isQuotientMap_quotient_mk'
  · intro x y h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hUc (Set.mem_univ x))
    have := congrFun h i
    rcases (W228A.mk_eq_iff _ x y).1 this with h' | ⟨h1, _⟩
    · exact h'
    · exact absurd hi h1
  · intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hUc (Set.mem_univ x))
    refine ⟨i, U i, hUo i, hi, ?_⟩
    intro u hu v _ huv
    rcases (W228A.mk_eq_iff _ u v).1 huv with h' | ⟨h1, _⟩
    · exact h'
    · exact absurd hu h1
  · intro s hinj
    have h1 := hfin s
    rw [Set.not_subset] at h1
    obtain ⟨z, -, hz⟩ := h1
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hUc (Set.mem_univ z))
    have h2 := hfin (insert k s)
    rw [Set.not_subset] at h2
    obtain ⟨w, -, hw⟩ := h2
    have hwk : w ∉ U k := fun h => hw (Set.mem_biUnion (Finset.mem_insert_self k s) h)
    have hzw : z ≠ w := fun h => hwk (h ▸ hk)
    apply hzw
    apply hinj
    funext i
    have hzi : z ∉ U i := fun h => hz (Set.mem_biUnion i.2 h)
    have hwi : w ∉ U i := fun h => hw (Set.mem_biUnion (Finset.mem_insert_of_mem i.2) h)
    exact (W228A.mk_eq_iff _ z w).2 (Or.inr ⟨hzi, hwi⟩)
