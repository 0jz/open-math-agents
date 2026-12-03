import OMAStatements.S_mo_186157
import Mathlib

namespace OMA.W265

open OMA.S_mo_186157 Topology

structure A where
  n : ℕ

instance : PartialOrder A where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

theorem A_le (x y : A) : x ≤ y ↔ x = y := Iff.rfl

theorem A_infinite : Infinite A :=
  Infinite.of_injective A.mk (fun _ _ h => A.mk.inj h)

theorem open_cases (s : Set A) (hs : IsOpen[intervalTopology A] s) : s = ∅ ∨ sᶜ.Finite := by
  induction hs with
  | basic s hs =>
    right
    rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [compl_compl]
      refine (Set.finite_singleton x).subset ?_
      intro y hy
      exact (A_le y x).1 hy
    · rw [compl_compl]
      refine (Set.finite_singleton x).subset ?_
      intro y hy
      exact ((A_le x y).1 hy).symm
  | univ => right; simp
  | inter s t _ _ hs ht =>
    rcases hs with rfl | hs
    · left; simp
    rcases ht with rfl | ht
    · left; simp
    right
    rw [Set.compl_inter]
    exact hs.union ht
  | sUnion S _ ih =>
    by_cases h : ∀ s ∈ S, s = ∅
    · left
      exact Set.sUnion_eq_empty.2 h
    · push Not at h
      obtain ⟨s, hsS, hne⟩ := h
      right
      rcases ih s hsS with h1 | h1
      · exact absurd h1 hne.ne_empty
      · refine h1.subset ?_
        exact Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hsS)

theorem open_cofinite (F : Set A) (hF : F.Finite) : IsOpen[intervalTopology A] Fᶜ := by
  let : TopologicalSpace A := intervalTopology A
  have h1 : Fᶜ = ⋂ x ∈ F, ({x} : Set A)ᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro hy x hx hyx
      exact hy (hyx ▸ hx)
    · intro h hy
      exact h y hy rfl
  rw [h1]
  refine hF.isOpen_biInter ?_
  intro x _
  refine TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨x, ?_⟩)
  congr 1

theorem not_dimLE (n : ℕ) : ¬ CoveringDimLE (intervalTopology A) n := by
  intro h
  let U : Fin (n + 2) → Set A := fun i => {x | x.n = i.val ∨ n + 2 ≤ x.n}
  have hUo : ∀ i, IsOpen[intervalTopology A] (U i) := by
    intro i
    have : U i = ((U i)ᶜ)ᶜ := (compl_compl _).symm
    rw [this]
    apply open_cofinite
    refine ((Set.finite_Iio (n + 2)).image A.mk).subset ?_
    intro x hx
    simp only [U, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_le] at hx
    exact ⟨x.n, hx.2, rfl⟩
  have hUc : (⋃ i, U i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_iUnion]
    by_cases hx : x.n < n + 2
    · exact ⟨⟨x.n, hx⟩, Or.inl rfl⟩
    · exact ⟨0, Or.inr (not_lt.1 hx)⟩
  obtain ⟨κ, hκ, V, hVo, hVc, hVr, hcard⟩ := h (Fin (n + 2)) U hUo hUc
  have := hκ
  have hex : ∀ i : Fin (n + 2), ∃ j, A.mk i.val ∈ V j := by
    intro i
    have : A.mk i.val ∈ ⋃ j, V j := by rw [hVc]; trivial
    exact Set.mem_iUnion.1 this
  choose j hj using hex
  have hinj : Function.Injective j := by
    intro i i' hii
    obtain ⟨k, hk⟩ := hVr (j i)
    have h1 : A.mk i.val ∈ U k := hk (hj i)
    have h2 : A.mk i'.val ∈ U k := hk (hii ▸ hj i')
    simp only [U, Set.mem_ofPred_eq] at h1 h2
    have e1 : i.val = k.val := by
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 (not_le.2 i.isLt)
    have e2 : i'.val = k.val := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 (not_le.2 i'.isLt)
    exact Fin.ext (e1.trans e2.symm)
  have hfin : (⋃ i, (V (j i))ᶜ).Finite := by
    apply Set.finite_iUnion
    intro i
    rcases open_cases _ (hVo (j i)) with h0 | h0
    · exact absurd (hj i) (by rw [h0]; exact Set.notMem_empty _)
    · exact h0
  have := A_infinite
  obtain ⟨x, hx⟩ := hfin.exists_notMem
  have hxV : ∀ i, x ∈ V (j i) := by
    intro i
    by_contra hc
    exact hx (Set.mem_iUnion.2 ⟨i, hc⟩)
  have hle : Nat.card (Fin (n + 2)) ≤ Nat.card {j // x ∈ V j} :=
    Nat.card_le_card_of_injective (fun i => (⟨j i, hxV i⟩ : {j // x ∈ V j}))
      (fun a b hab => hinj (Subtype.mk.inj hab))
  rw [Nat.card_fin] at hle
  have := hcard x
  omega

theorem dim_top : coveringDim (intervalTopology A) = ⊤ := by
  unfold coveringDim
  have : {d : ℕ∞ | ∃ n : ℕ, d = n ∧ CoveringDimLE (intervalTopology A) n} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨n, _, hn⟩
    exact not_dimLE n hn
  rw [this, sInf_empty]

theorem orderDim_lt : orderDim A < Cardinal.aleph0 := by
  let L : Set (A → A → Prop) := {fun x y => x.n ≤ y.n, fun x y => y.n ≤ x.n}
  have hL : L.Finite := by simp [L]
  refine lt_of_le_of_lt (csInf_le' ⟨L, ?_, ?_, rfl⟩) hL.lt_aleph0
  · intro r hr
    rcases hr with rfl | rfl
    · refine ⟨fun x => le_refl _, fun x y z h1 h2 => le_trans h1 h2, ?_, fun x y => le_total _ _⟩
      intro x y h1 h2
      cases x; cases y
      simp only at h1 h2
      congr 1
      omega
    · refine ⟨fun x => le_refl _, fun x y z h1 h2 => le_trans h2 h1, ?_, fun x y => le_total _ _⟩
      intro x y h1 h2
      cases x; cases y
      simp only at h1 h2
      congr 1
      omega
  · intro x y
    rw [A_le]
    constructor
    · rintro rfl r hr
      rcases hr with rfl | rfl
      · exact le_refl _
      · exact le_refl _
    · intro h
      have h1 : x.n ≤ y.n := h _ (Or.inl rfl)
      have h2 : y.n ≤ x.n := h _ (Or.inr rfl)
      cases x; cases y
      simp only at h1 h2
      congr 1
      omega

end OMA.W265

theorem OMA.solution : type_of% @OMA.S_mo_186157.main := by
  refine ⟨OMA.W265.A, inferInstance, ?_⟩
  rw [OMA.W265.dim_top, Cardinal.ofENat_top]
  exact OMA.W265.orderDim_lt
