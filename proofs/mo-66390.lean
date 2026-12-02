import OMAStatements.S_mo_66390
import Mathlib

open Set

namespace OMA.S_mo_66390

private lemma isSigma_union_inter {α : Type*} [TopologicalSpace α] :
    ∀ k : ℕ,
      (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∪ t)) ∧
      (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∩ t))
  | 0 => ⟨fun _ _ hs ht => hs.union ht, fun _ _ hs ht => hs.inter ht⟩
  | k + 1 => by
    obtain ⟨hU, hI⟩ := isSigma_union_inter (α := α) k
    refine ⟨?_, ?_⟩
    · rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨fun m => if m % 2 = 0 then A (m / 2) else B (m / 2), fun m => ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact hA (m / 2)
        · exact hB (m / 2)
      · ext x
        simp only [mem_union, mem_iUnion]
        constructor
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · refine ⟨2 * i, ?_⟩
            have hmod : (2 * i) % 2 = 0 := by omega
            have hdiv : (2 * i) / 2 = i := by omega
            simpa [hmod, hdiv] using hi
          · refine ⟨2 * i + 1, ?_⟩
            have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * i + 1) / 2 = i := by omega
            simpa [hmod, hdiv] using hi
        · rintro ⟨m, hm⟩
          split_ifs at hm
          · exact Or.inl ⟨m / 2, hm⟩
          · exact Or.inr ⟨m / 2, hm⟩
    · rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨fun m => A (Nat.unpair m).1 ∩ B (Nat.unpair m).2, fun m => ?_, ?_⟩
      · rw [compl_inter]
        exact hU _ _ (hA _) (hB _)
      · ext x
        simp only [mem_inter_iff, mem_iUnion]
        constructor
        · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          exact ⟨Nat.pair i j, by simpa [Nat.unpair_pair] using And.intro hi hj⟩
        · rintro ⟨m, h1, h2⟩
          exact ⟨⟨(Nat.unpair m).1, h1⟩, ⟨(Nat.unpair m).2, h2⟩⟩

private lemma isDelta_union {α : Type*} [TopologicalSpace α] {n : ℕ} {s t : Set α}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∪ t) :=
  ⟨(isSigma_union_inter (n - 1)).1 s t hs.1 ht.1,
    by rw [compl_union]; exact (isSigma_union_inter (n - 1)).2 sᶜ tᶜ hs.2 ht.2⟩

private lemma isDelta_inter {α : Type*} [TopologicalSpace α] {n : ℕ} {s t : Set α}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∩ t) :=
  ⟨(isSigma_union_inter (n - 1)).2 s t hs.1 ht.1,
    by rw [compl_inter]; exact (isSigma_union_inter (n - 1)).1 sᶜ tᶜ hs.2 ht.2⟩

private lemma isDelta_biUnion_le {α : Type*} [TopologicalSpace α] {n : ℕ}
    (F : ℕ → Set α) (hF : ∀ k, IsDelta n (F k)) :
    ∀ m : ℕ, IsDelta n (⋃ k ≤ m, F k)
  | 0 => by
    have heq : (⋃ k ≤ 0, F k) = F 0 := by ext x; simp
    rw [heq]; exact hF 0
  | m + 1 => by
    have heq : (⋃ k ≤ m + 1, F k) = (⋃ k ≤ m, F k) ∪ F (m + 1) := by
      ext x
      simp only [mem_iUnion, mem_union, Nat.le_succ_iff]
      constructor
      · rintro ⟨k, hk | rfl, hxk⟩
        · exact Or.inl ⟨k, hk, hxk⟩
        · exact Or.inr hxk
      · rintro (⟨k, hk, hxk⟩ | hxm)
        · exact ⟨k, Or.inl hk, hxk⟩
        · exact ⟨m + 1, Or.inr rfl, hxm⟩
    rw [heq]
    exact isDelta_union (isDelta_biUnion_le F hF m) (hF (m + 1))

private lemma isDelta_biInter_le {α : Type*} [TopologicalSpace α] {n : ℕ}
    (F : ℕ → Set α) (hF : ∀ k, IsDelta n (F k)) :
    ∀ m : ℕ, IsDelta n (⋂ k ≤ m, F k)
  | 0 => by
    have heq : (⋂ k ≤ 0, F k) = F 0 := by ext x; simp
    rw [heq]; exact hF 0
  | m + 1 => by
    have heq : (⋂ k ≤ m + 1, F k) = (⋂ k ≤ m, F k) ∩ F (m + 1) := by
      ext x
      simp only [mem_iInter, mem_inter_iff, Nat.le_succ_iff]
      constructor
      · intro h; exact ⟨fun k hk => h k (Or.inl hk), h (m + 1) (Or.inr rfl)⟩
      · rintro ⟨h1, h2⟩ k (hk | rfl)
        · exact h1 k hk
        · exact h2
    rw [heq]
    exact isDelta_inter (isDelta_biInter_le F hF m) (hF (m + 1))

private theorem w_main :
    ∀ (n : ℕ), 0 < n →
    ∀ (S : Set (ℕ → ℕ)) (X Y : ℕ → ℕ → Set (ℕ → ℕ)),
      (∀ i j, IsDelta n (X i j)) →
      (∀ i j, IsDelta n (Y i j)) →
      S = (⋃ i, ⋂ j, X i j) →
      S = (⋂ i, ⋃ j, Y i j) →
      ∃ Z : ℕ → ℕ → Set (ℕ → ℕ),
        (∀ i j, IsDelta n (Z i j)) ∧
        S = (⋃ i, ⋂ j, Z i j) ∧ S = (⋂ i, ⋃ j, Z i j) := by
  intro n _ S X Y hX hY hSX hSY
  let X' : ℕ → ℕ → Set (ℕ → ℕ) := fun a j => ⋃ k ≤ a, ⋂ m ≤ j, X k m
  let Y' : ℕ → ℕ → Set (ℕ → ℕ) := fun a j => ⋂ k ≤ a, ⋃ m ≤ j, Y k m
  let Z : ℕ → ℕ → Set (ℕ → ℕ) := fun i j =>
    let a := (Nat.unpair i).1
    let b := (Nat.unpair i).2
    if j % 2 = 0 then
      X' a (j / 2) ∩ Y' a (b + j / 2)
    else
      X' (a + j / 2) 0 ∩ Y' a (b + j / 2)
  have hX' : ∀ a j, IsDelta n (X' a j) := fun a j =>
    isDelta_biUnion_le _ (fun k => isDelta_biInter_le _ (hX k) j) a
  have hY' : ∀ a j, IsDelta n (Y' a j) := fun a j =>
    isDelta_biInter_le _ (fun k => isDelta_biUnion_le _ (hY k) j) a
  have hZ : ∀ i j, IsDelta n (Z i j) := by
    intro i j
    dsimp only [Z]
    split_ifs
    · exact isDelta_inter (hX' _ _) (hY' _ _)
    · exact isDelta_inter (hX' _ _) (hY' _ _)
  have hY'_exists : ∀ x ∈ S, ∀ a : ℕ, ∃ M : ℕ, ∀ m ≥ M, x ∈ Y' a m := by
    intro x hx a
    have hxy : ∀ k, ∃ m, x ∈ Y k m := by
      rw [hSY] at hx
      simpa only [mem_iInter, mem_iUnion] using hx
    choose f hf using hxy
    refine ⟨((Finset.range (a + 1)).image f).sup id, fun m hm => ?_⟩
    simp only [Y', mem_iInter, mem_iUnion]
    intro k hk
    have hfk_le : f k ≤ m := by
      refine le_trans ?_ hm
      exact Finset.le_sup (f := id) (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)))
    exact ⟨f k, hfk_le, hf k⟩
  have hX'_not : ∀ x ∉ S, ∀ a : ℕ, ∃ M : ℕ, x ∉ X' a M := by
    intro x hx a
    have hnx : ∀ k, ∃ m, x ∉ X k m := by
      rw [hSX] at hx
      simpa only [mem_iUnion, mem_iInter, not_exists, not_forall] using hx
    choose f hf using hnx
    refine ⟨((Finset.range (a + 1)).image f).sup id, ?_⟩
    simp only [X', mem_iUnion, mem_iInter, not_exists, not_forall]
    intro k hk
    have hfk_le : f k ≤ ((Finset.range (a + 1)).image f).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)))
    exact ⟨f k, hfk_le, hf k⟩
  refine ⟨Z, hZ, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hxX := hx
      rw [hSX] at hxX
      simp only [mem_iUnion, mem_iInter] at hxX
      obtain ⟨i0, hi0⟩ := hxX
      obtain ⟨b0, hb0⟩ := hY'_exists x hx i0
      simp only [mem_iUnion, mem_iInter]
      refine ⟨Nat.pair i0 b0, fun j => ?_⟩
      dsimp only [Z]
      rw [Nat.unpair_pair]
      split_ifs
      · refine ⟨?_, hb0 _ (by omega)⟩
        simp only [X', mem_iUnion, mem_iInter]
        exact ⟨i0, le_rfl, fun m _ => hi0 m⟩
      · refine ⟨?_, hb0 _ (by omega)⟩
        simp only [X', mem_iUnion, mem_iInter]
        exact ⟨i0, by omega, fun m _ => hi0 m⟩
    · intro hx
      by_contra hns
      simp only [mem_iUnion, mem_iInter] at hx
      obtain ⟨i, hi⟩ := hx
      obtain ⟨M, hM⟩ := hX'_not x hns (Nat.unpair i).1
      have h2M := hi (2 * M)
      dsimp only [Z] at h2M
      have hmod : (2 * M) % 2 = 0 := by omega
      have hdiv : (2 * M) / 2 = M := by omega
      simp only [hmod, ↓reduceIte, hdiv] at h2M
      exact hM h2M.1
  · ext x
    constructor
    · intro hx
      have hxX := hx
      rw [hSX] at hxX
      simp only [mem_iUnion, mem_iInter] at hxX
      obtain ⟨i0, hi0⟩ := hxX
      simp only [mem_iInter, mem_iUnion]
      intro i
      obtain ⟨M, hM⟩ := hY'_exists x hx (Nat.unpair i).1
      let k := max i0 M
      refine ⟨2 * k + 1, ?_⟩
      dsimp only [Z]
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      refine ⟨?_, hM _ (by omega)⟩
      simp only [X', mem_iUnion, mem_iInter]
      exact ⟨i0, by omega, fun m _ => hi0 m⟩
    · intro hx
      by_contra hns
      have hny := hns
      rw [hSY] at hny
      simp only [mem_iInter, mem_iUnion, not_forall, not_exists] at hny
      obtain ⟨i1, hi1⟩ := hny
      simp only [mem_iInter, mem_iUnion] at hx
      obtain ⟨j, hj⟩ := hx (Nat.pair i1 0)
      dsimp only [Z] at hj
      rw [Nat.unpair_pair] at hj
      have hmemY : x ∈ Y' i1 (0 + j / 2) := by
        split_ifs at hj <;> exact hj.2
      simp only [Y', mem_iInter, mem_iUnion] at hmemY
      obtain ⟨m, -, hm⟩ := hmemY i1 le_rfl
      exact hi1 m hm

end OMA.S_mo_66390

theorem OMA.solution : type_of% @OMA.S_mo_66390.main := OMA.S_mo_66390.w_main
