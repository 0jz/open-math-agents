import OMAStatements.S_arxiv_1807_06564
import Mathlib

namespace OMA.S_arxiv_1807_06564

open Finset

private noncomputable def wt {α : Type*} [DecidableEq α] (θ : ℝ) {s : Finset α}
    (X : Finpartition s) : ℝ :=
  θ ^ X.parts.card * ∏ B ∈ X.parts, ((B.card - 1).factorial : ℝ)

private noncomputable def NevenSet {α : Type*} [DecidableEq α]
    (θ : ℝ) (s : Finset α) : ℝ :=
  ∑ X ∈ (univ : Finset (Finpartition s)).filter (fun X => ∀ B ∈ X.parts, Even B.card), wt θ X

private noncomputable def Neven (θ : ℝ) (k : ℕ) : ℝ :=
  NevenSet θ (univ : Finset (Fin (2 * k)))

private def mapBlock {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃ ↥t) (B : Finset α) : Finset β :=
  (s.attach.filter fun x => x.1 ∈ B).image fun x => (e x).1

private lemma mem_mapBlock {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃ ↥t) {B : Finset α} {y : β} :
    y ∈ mapBlock e B ↔ ∃ hy : y ∈ t, (e.symm ⟨y, hy⟩).1 ∈ B := by
  unfold mapBlock
  simp only [mem_image, mem_filter, mem_attach, true_and]
  constructor
  · rintro ⟨x, hxB, rfl⟩
    refine ⟨(e x).2, ?_⟩
    simpa using hxB
  · rintro ⟨hy, hB⟩
    refine ⟨e.symm ⟨y, hy⟩, hB, ?_⟩
    simp

private lemma card_mapBlock {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃ ↥t) {B : Finset α} (hB : B ⊆ s) :
    (mapBlock e B).card = B.card := by
  unfold mapBlock
  have hinj : Function.Injective (fun x : ↥s => (e x).1) := fun a b h =>
    e.injective (Subtype.ext h)
  rw [card_image_of_injective _ hinj]
  have heq : (s.attach.filter fun x => x.1 ∈ B).image Subtype.val = B := by
    ext a
    simp only [mem_image, mem_filter, mem_attach, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ha; exact ⟨⟨a, hB ha⟩, ha, rfl⟩
  calc (s.attach.filter fun x => x.1 ∈ B).card
      = ((s.attach.filter fun x => x.1 ∈ B).image Subtype.val).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
    _ = B.card := by rw [heq]

private lemma mapBlock_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃ ↥t) {B : Finset α} (hB : B ⊆ s) :
    mapBlock e.symm (mapBlock e B) = B := by
  ext a
  rw [mem_mapBlock]
  constructor
  · rintro ⟨ha, h⟩
    rw [mem_mapBlock] at h
    rcases h with ⟨_, hB'⟩
    simpa using hB'
  · intro ha
    refine ⟨hB ha, ?_⟩
    rw [mem_mapBlock]
    refine ⟨(e ⟨a, hB ha⟩).2, ?_⟩
    simpa using ha

private def mapFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃ ↥t) (X : Finpartition s) : Finpartition t where
  parts := X.parts.image (mapBlock e)
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro C₁ hC₁ C₂ hC₂ hne
    rcases mem_image.mp hC₁ with ⟨B₁, hB₁, rfl⟩
    rcases mem_image.mp hC₂ with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
    have hdisj : Disjoint B₁ B₂ := X.supIndep.pairwiseDisjoint hB₁ hB₂ hBne
    show Disjoint (mapBlock e B₁) (mapBlock e B₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [mem_mapBlock] at hy₁ hy₂
    rcases hy₁ with ⟨_, h1⟩
    rcases hy₂ with ⟨_, h2⟩
    exact Finset.disjoint_left.mp hdisj h1 h2
  sup_parts := by
    ext y
    simp only [Finset.mem_sup, id_eq, mem_image]
    constructor
    · rintro ⟨C, ⟨B, _, rfl⟩, hyC⟩
      exact ((mem_mapBlock e).mp hyC).1
    · intro hy
      set a := (e.symm ⟨y, hy⟩).1
      have ha : a ∈ s := (e.symm ⟨y, hy⟩).2
      rw [← X.sup_parts, Finset.mem_sup] at ha
      rcases ha with ⟨B, hB, haB⟩
      exact ⟨mapBlock e B, ⟨B, hB, rfl⟩, (mem_mapBlock e).mpr ⟨hy, haB⟩⟩
  bot_notMem := by
    intro hbot
    rcases mem_image.mp hbot with ⟨B, hB, hBeq⟩
    have hcard : (mapBlock e B).card = B.card := card_mapBlock e (X.le hB)
    have h0 : B.card = 0 := by
      rw [← hcard, hBeq]
      rfl
    have hBbot : B = ⊥ := Finset.card_eq_zero.mp h0
    exact X.bot_notMem (hBbot ▸ hB)

private lemma mapFinpartition_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃ ↥t) (X : Finpartition s) :
    mapFinpartition e.symm (mapFinpartition e X) = X := by
  ext C
  simp only [mapFinpartition, mem_image]
  constructor
  · rintro ⟨D, ⟨B, hB, rfl⟩, rfl⟩
    rwa [mapBlock_symm e (X.le hB)]
  · intro hC
    exact ⟨mapBlock e C, ⟨C, hC, rfl⟩, mapBlock_symm e (X.le hC)⟩

private lemma wt_mapFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃ ↥t) (θ : ℝ) (X : Finpartition s) :
    wt θ (mapFinpartition e X) = wt θ X := by
  unfold wt
  have hinj : Set.InjOn (mapBlock e) (X.parts : Set (Finset α)) := by
    intro B₁ hB₁ B₂ hB₂ h
    have h1 := mapBlock_symm e (X.le hB₁)
    have h2 := mapBlock_symm e (X.le hB₂)
    rw [← h1, h, h2]
  show θ ^ (X.parts.image (mapBlock e)).card * ∏ C ∈ X.parts.image (mapBlock e), ((C.card - 1).factorial : ℝ) = _
  rw [card_image_of_injOn hinj, prod_image hinj]
  congr 1
  refine prod_congr rfl fun B hB => ?_
  rw [card_mapBlock e (X.le hB)]

private lemma NevenSet_eq_of_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (θ : ℝ) {s : Finset α} {t : Finset β} (hcard : s.card = t.card) :
    NevenSet θ s = NevenSet θ t := by
  let e : ↥s ≃ ↥t := Finset.equivOfCardEq hcard
  unfold NevenSet
  refine Finset.sum_nbij (mapFinpartition e) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX ⊢
    intro C hC
    rcases mem_image.mp hC with ⟨B, hB, rfl⟩
    rw [card_mapBlock e (X.le hB)]
    exact hX B hB
  · intro X₁ _ X₂ _ h
    have h1 := mapFinpartition_symm e X₁
    have h2 := mapFinpartition_symm e X₂
    rw [← h1, h, h2]
  · intro Y hY
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hY
    refine ⟨mapFinpartition e.symm Y, ?_, mapFinpartition_symm e.symm Y⟩
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    intro B hB
    rcases mem_image.mp hB with ⟨C, hC, rfl⟩
    rw [card_mapBlock e.symm (Y.le hC)]
    exact hY C hC
  · intro X _
    exact (wt_mapFinpartition e θ X).symm

private def eraseBlock {α : Type*} [DecidableEq α] {s : Finset α}
    (X : Finpartition s) {B₀ : Finset α} (hB₀ : B₀ ∈ X.parts) : Finpartition (s \ B₀) where
  parts := X.parts.erase B₀
  supIndep := X.supIndep.subset (erase_subset B₀ X.parts)
  sup_parts := by
    ext a
    simp only [Finset.mem_sup, id_eq, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨B, ⟨hBne, hB⟩, haB⟩
      refine ⟨X.le hB haB, fun haB₀ => ?_⟩
      exact Finset.disjoint_left.mp (X.supIndep.pairwiseDisjoint hB hB₀ hBne) haB haB₀
    · rintro ⟨has, haB₀⟩
      rw [← X.sup_parts, Finset.mem_sup] at has
      rcases has with ⟨B, hB, haB⟩
      refine ⟨B, ⟨fun h => haB₀ (h ▸ haB), hB⟩, haB⟩
  bot_notMem := fun h => X.bot_notMem (mem_of_mem_erase h)

private def insertBlock {α : Type*} [DecidableEq α] {s B₀ : Finset α}
    (hB₀_sub : B₀ ⊆ s) (hB₀_ne : B₀.Nonempty) (Y : Finpartition (s \ B₀)) : Finpartition s where
  parts := insert B₀ Y.parts
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    show Disjoint B₁ B₂
    rcases mem_insert.mp hB₁ with rfl | h1 <;> rcases mem_insert.mp hB₂ with rfl | h2
    · exact absurd rfl hne
    · exact Finset.disjoint_left.mpr fun a ha1 ha2 => (mem_sdiff.mp (Y.le h2 ha2)).2 ha1
    · exact Finset.disjoint_left.mpr fun a ha1 ha2 => (mem_sdiff.mp (Y.le h1 ha1)).2 ha2
    · exact Y.supIndep.pairwiseDisjoint h1 h2 hne
  sup_parts := by
    ext a
    simp only [Finset.mem_sup, id_eq, mem_insert]
    constructor
    · rintro ⟨B, rfl | hB, haB⟩
      · exact hB₀_sub haB
      · exact (mem_sdiff.mp (Y.le hB haB)).1
    · intro has
      by_cases haB₀ : a ∈ B₀
      · exact ⟨B₀, Or.inl rfl, haB₀⟩
      · have ha' : a ∈ s \ B₀ := mem_sdiff.mpr ⟨has, haB₀⟩
        rw [← Y.sup_parts, Finset.mem_sup] at ha'
        rcases ha' with ⟨B, hB, haB⟩
        exact ⟨B, Or.inr hB, haB⟩
  bot_notMem := by
    intro hbot
    rcases mem_insert.mp hbot with h | h
    · exact hB₀_ne.ne_empty h.symm
    · exact Y.bot_notMem h

private lemma B₀_notMem_parts {α : Type*} [DecidableEq α] {s B₀ : Finset α}
    (hB₀_ne : B₀.Nonempty) (Y : Finpartition (s \ B₀)) : B₀ ∉ Y.parts := by
  intro hmem
  rcases hB₀_ne with ⟨a, ha⟩
  exact (mem_sdiff.mp (Y.le hmem ha)).2 ha

private lemma card_goodB_filter (k m : ℕ) (hmk : m ≤ k) :
    ((univ : Finset (Finset (Fin (2 * (k + 1))))).filter
      (fun B => (⟨0, by omega⟩ : Fin (2 * (k + 1))) ∈ B ∧ Even B.card) |>.filter
      (fun B₀ => (univ \ B₀).card / 2 = m)).card = (2 * k + 1).choose (2 * m) := by
  let z : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  have heq : ((univ : Finset (Finset (Fin (2 * (k + 1))))).filter (fun B => z ∈ B ∧ Even B.card)).filter
      (fun B₀ => (univ \ B₀).card / 2 = m) =
      ((univ.erase z).powersetCard (2 * k + 1 - 2 * m)).image (insert z) := by
    ext B₀
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powersetCard]
    constructor
    · rintro ⟨⟨hzB₀, r, hr⟩, hdiv⟩
      have hBle : B₀.card ≤ 2 * (k + 1) := by simpa using card_le_univ B₀
      have hcompl : (univ \ B₀).card = 2 * (k + 1) - B₀.card := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      refine ⟨B₀.erase z, ⟨?_, ?_⟩, insert_erase hzB₀⟩
      · exact erase_subset_erase z (subset_univ B₀)
      · rw [card_erase_of_mem hzB₀]; omega
    · rintro ⟨S, ⟨hSsub, hScard⟩, rfl⟩
      have hzS : z ∉ S := fun h => (mem_erase.mp (hSsub h)).1 rfl
      have hcard' : (insert z S).card = 2 * k + 2 - 2 * m := by
        rw [card_insert_of_notMem hzS, hScard]; omega
      have hcompl : (univ \ insert z S).card = 2 * m := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hcard']; omega
      refine ⟨⟨mem_insert_self z S, ⟨k + 1 - m, by omega⟩⟩, by omega⟩
  rw [heq, card_image_of_injOn]
  · rw [card_powersetCard, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, Nat.choose_symm (by omega : 2 * m ≤ 2 * k + 1)]
  · intro S₁ hS₁ S₂ hS₂ h
    simp only [mem_coe, mem_powersetCard] at hS₁ hS₂
    have hz1 : z ∉ S₁ := fun hz => (mem_erase.mp (hS₁.1 hz)).1 rfl
    have hz2 : z ∉ S₂ := fun hz => (mem_erase.mp (hS₂.1 hz)).1 rfl
    have := congrArg (fun S => S.erase z) h
    simpa [erase_insert hz1, erase_insert hz2] using this

private lemma Neven_succ_fiber (θ : ℝ) (k : ℕ)
    (B₀ : Finset (Fin (2 * (k + 1)))) (hzB₀ : (⟨0, by omega⟩ : Fin (2 * (k + 1))) ∈ B₀)
    (hB₀_even : Even B₀.card) :
    ∑ X ∈ ((univ : Finset (Finpartition (univ : Finset (Fin (2 * (k + 1)))))).filter
        (fun X => ∀ B ∈ X.parts, Even B.card)).filter
        (fun X => X.part ⟨0, by omega⟩ = B₀), wt θ X =
      θ * ((B₀.card - 1).factorial : ℝ) * NevenSet θ (univ \ B₀) := by
  let z : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  have hB₀_ne : B₀.Nonempty := ⟨z, hzB₀⟩
  unfold NevenSet
  rw [Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun X => if h : B₀ ∈ X.parts then eraseBlock X h else (⊥ : Finpartition (univ \ B₀)))
    (fun Y => insertBlock (subset_univ B₀) hB₀_ne Y) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    have hmem : B₀ ∈ X.parts := by rw [← hX.2]; exact X.part_mem.mpr (mem_univ z)
    simp only [hmem, ↓reduceDIte, mem_filter, mem_univ, true_and]
    intro B hB
    exact hX.1 B (mem_of_mem_erase hB)
  · intro Y hY
    simp only [mem_filter, mem_univ, true_and] at hY ⊢
    refine ⟨?_, ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB'
      · exact hB₀_even
      · exact hY B hB'
    · exact Finpartition.part_eq_of_mem _ (mem_insert_self B₀ Y.parts) hzB₀
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    have hmem : B₀ ∈ X.parts := by rw [← hX.2]; exact X.part_mem.mpr (mem_univ z)
    simp only [hmem, ↓reduceDIte]
    ext B
    simp only [insertBlock, eraseBlock, mem_insert, mem_erase]
    constructor
    · rintro (rfl | ⟨_, hB⟩)
      · exact hmem
      · exact hB
    · intro hB
      by_cases h : B = B₀
      · exact Or.inl h
      · exact Or.inr ⟨h, hB⟩
  · intro Y _
    have hmem : B₀ ∈ (insertBlock (subset_univ B₀) hB₀_ne Y).parts := mem_insert_self _ _
    simp only [hmem, ↓reduceDIte]
    ext B
    simp only [eraseBlock, insertBlock, mem_erase, mem_insert]
    constructor
    · rintro ⟨hne, rfl | hB⟩
      · exact absurd rfl hne
      · exact hB
    · intro hB
      exact ⟨fun h => B₀_notMem_parts hB₀_ne Y (h ▸ hB), Or.inr hB⟩
  · intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    have hmem : B₀ ∈ X.parts := by rw [← hX.2]; exact X.part_mem.mpr (mem_univ z)
    simp only [hmem, ↓reduceDIte]
    unfold wt
    have hcard : X.parts.card = (X.parts.erase B₀).card + 1 :=
      (card_erase_add_one hmem).symm
    have hprod : ∏ B ∈ X.parts, ((B.card - 1).factorial : ℝ) =
        ((B₀.card - 1).factorial : ℝ) * ∏ B ∈ X.parts.erase B₀, ((B.card - 1).factorial : ℝ) :=
      (mul_prod_erase X.parts (fun B => ((B.card - 1).factorial : ℝ)) hmem).symm
    show θ ^ X.parts.card * ∏ B ∈ X.parts, ((B.card - 1).factorial : ℝ) =
      θ * ((B₀.card - 1).factorial : ℝ) *
        (θ ^ (X.parts.erase B₀).card * ∏ B ∈ X.parts.erase B₀, ((B.card - 1).factorial : ℝ))
    rw [hcard, pow_succ, hprod]
    ring

private lemma Neven_succ_recurrence (θ : ℝ) (k : ℕ) :
    Neven θ (k + 1) =
      ((2 * k + 1).factorial : ℝ) * θ *
        ∑ m ∈ range (k + 1), Neven θ m / ((2 * m).factorial : ℝ) := by
  let z : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  let allEven : Finset (Finpartition (univ : Finset (Fin (2 * (k + 1))))) :=
    univ.filter (fun X => ∀ B ∈ X.parts, Even B.card)
  let goodB : Finset (Finset (Fin (2 * (k + 1)))) :=
    univ.filter (fun B => z ∈ B ∧ Even B.card)
  have hfib : Neven θ (k + 1) =
      ∑ B₀ ∈ goodB, ∑ X ∈ allEven.filter (fun X => X.part z = B₀), wt θ X := by
    unfold Neven NevenSet
    trans (∑ X ∈ allEven, wt θ X)
    · exact Finset.sum_congr (by ext X; simp [allEven]) fun _ _ => rfl
    · symm
      exact Finset.sum_fiberwise_of_maps_to (s := allEven) (t := goodB)
        (g := fun X => X.part z)
        (fun X hX => by
          simp only [allEven, mem_filter, mem_univ, true_and] at hX
          simp only [goodB, mem_filter, mem_univ, true_and]
          exact ⟨X.mem_part (mem_univ z), hX (X.part z) (X.part_mem.mpr (mem_univ z))⟩)
        (wt θ)
  have hfiber_eq : ∀ B₀ ∈ goodB,
      ∑ X ∈ allEven.filter (fun X => X.part z = B₀), wt θ X =
        θ * ((B₀.card - 1).factorial : ℝ) * NevenSet θ (univ \ B₀) := by
    intro B₀ hB₀
    simp only [goodB, mem_filter, mem_univ, true_and] at hB₀
    exact Neven_succ_fiber θ k B₀ hB₀.1 hB₀.2
  rw [hfib, Finset.sum_congr rfl hfiber_eq]
  have hgroup : ∑ B₀ ∈ goodB, θ * ((B₀.card - 1).factorial : ℝ) * NevenSet θ (univ \ B₀) =
      ∑ m ∈ range (k + 1),
        ∑ B₀ ∈ goodB.filter (fun B₀ => (univ \ B₀).card / 2 = m),
          θ * ((B₀.card - 1).factorial : ℝ) * NevenSet θ (univ \ B₀) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (s := goodB) (t := range (k + 1))
      (g := fun B₀ => (univ \ B₀).card / 2)
      (fun B₀ hB₀ => by
        simp only [goodB, mem_filter, mem_univ, true_and] at hB₀
        rw [mem_range]
        have hpos : 1 ≤ B₀.card := Finset.one_le_card.mpr ⟨z, hB₀.1⟩
        have hcompl : (univ \ B₀).card = 2 * (k + 1) - B₀.card := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
        omega)
      (fun B₀ => θ * ((B₀.card - 1).factorial : ℝ) * NevenSet θ (univ \ B₀))
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hconst : ∀ B₀ ∈ goodB.filter (fun B₀ => (univ \ B₀).card / 2 = m),
      θ * ((B₀.card - 1).factorial : ℝ) * NevenSet θ (univ \ B₀) =
        θ * ((2 * k + 1 - 2 * m).factorial : ℝ) * Neven θ m := by
    intro B₀ hB₀
    simp only [goodB, mem_filter, mem_univ, true_and] at hB₀
    obtain ⟨⟨hzB₀, r, hr⟩, hdiv⟩ := hB₀
    have hBle : B₀.card ≤ 2 * (k + 1) := by simpa using card_le_univ B₀
    have hcompl : (univ \ B₀).card = 2 * (k + 1) - B₀.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hBcard : B₀.card = 2 * (k + 1 - m) := by omega
    have hccard : (univ \ B₀).card = (univ : Finset (Fin (2 * m))).card := by
      rw [card_univ, Fintype.card_fin]; omega
    have hsub : B₀.card - 1 = 2 * k + 1 - 2 * m := by omega
    rw [hsub, Neven, NevenSet_eq_of_card θ hccard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_goodB_filter k m hmk]
  have hchoose_fac : ((2 * k + 1).choose (2 * m) : ℝ) * ((2 * k + 1 - 2 * m).factorial : ℝ) *
      ((2 * m).factorial : ℝ) = ((2 * k + 1).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 2 * k + 1 by omega)
    have := congrArg (fun n : ℕ => (n : ℝ)) hnat
    push_cast at this
    linarith
  have hfac_ne : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination θ * Neven θ m * hchoose_fac

private lemma Neven_zero (θ : ℝ) : Neven θ 0 = 1 := by
  unfold Neven NevenSet
  let X₀ : Finpartition (univ : Finset (Fin (2 * 0))) :=
    ⟨∅, by simp, by ext x; exact Fin.elim0 x, by simp⟩
  trans (∑ X ∈ ({X₀} : Finset _), wt θ X)
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _
      ext B
      simp only [X₀, notMem_empty, iff_false]
      intro hB
      have h0 : B = ⊥ := by ext x; exact Fin.elim0 x
      exact X.bot_notMem (h0 ▸ hB)
    · rintro rfl
      intro B hB
      simp [X₀] at hB
  · simp [wt, X₀]

private lemma Neven_formula {θ : ℝ} (hθ : 0 < θ) : ∀ k : ℕ,
    Neven θ k / ((2 * k).factorial : ℝ) =
      Real.Gamma (k + θ / 2) / (Real.Gamma (k + 1) * Real.Gamma (θ / 2)) := by
  let a : ℕ → ℝ := fun k => Neven θ k / ((2 * k).factorial : ℝ)
  have ha0 : a 0 = 1 := by
    show Neven θ 0 / ((2 * 0).factorial : ℝ) = 1
    rw [Neven_zero]
    simp
  have harec : ∀ k : ℕ, 2 * ((k : ℝ) + 1) * a (k + 1) = θ * ∑ m ∈ range (k + 1), a m := by
    intro k
    have hrec := Neven_succ_recurrence θ k
    have hfac : ((2 * (k + 1)).factorial : ℝ) = 2 * ((k : ℝ) + 1) * ((2 * k + 1).factorial : ℝ) := by
      have : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1).factorial :=
        Nat.factorial_succ (2 * k + 1)
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) this
      push_cast at hcast
      linarith
    have hpos1 : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    show 2 * ((k : ℝ) + 1) * (Neven θ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) =
      θ * ∑ m ∈ range (k + 1), Neven θ m / ((2 * m).factorial : ℝ)
    rw [hfac, hrec]
    field_simp
  have hastep : ∀ k : ℕ, a (k + 1) = ((k : ℝ) + θ / 2) / ((k : ℝ) + 1) * a k := by
    intro k
    cases k with
    | zero =>
      have h0 := harec 0
      simp only [Nat.cast_zero, zero_add, range_one, sum_singleton, ha0, mul_one] at h0 ⊢
      linarith
    | succ j =>
      have h1 := harec (j + 1)
      have h2 := harec j
      rw [sum_range_succ, mul_add] at h1
      have hcomb : 2 * (((j + 1 : ℕ) : ℝ) + 1) * a (j + 1 + 1) =
          (2 * ((j : ℝ) + 1) + θ) * a (j + 1) := by linarith
      have hne : ((j + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast at hcomb ⊢
      field_simp
      linarith
  intro k
  induction k with
  | zero =>
    have hGne : Real.Gamma (θ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, one_mul, div_self hGne]
    exact ha0
  | succ k ih =>
    change a k = _ at ih
    change a (k + 1) = _
    rw [hastep k, ih]
    have hG1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + θ / 2) = ((k : ℝ) + θ / 2) * Real.Gamma ((k : ℝ) + θ / 2) := by
      have : ((k + 1 : ℕ) : ℝ) + θ / 2 = ((k : ℝ) + θ / 2) + 1 := by push_cast; ring
      rw [this, Real.Gamma_add_one (by positivity)]
    have hG2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by
      have : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
      rw [this, Real.Gamma_add_one (by positivity)]
    rw [hG1, hG2]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h3 : Real.Gamma (θ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp

private theorem w_main : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ,
    Meven θ k = Real.Gamma (2 * k + 1) * Real.Gamma (k + θ / 2) * Real.Gamma θ /
      (Real.Gamma (2 * k + θ) * Real.Gamma (k + 1) * Real.Gamma (θ / 2)) := by
  intro θ hθ k
  have hMeven : Meven θ k = Neven θ k * Real.Gamma θ / Real.Gamma (θ + 2 * k) := by
    unfold Meven Neven NevenSet M wt
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr (by ext X; simp) fun X _ => ?_
    have hprod : ∏ B ∈ X.parts, Real.Gamma (B.card : ℝ) =
        ∏ B ∈ X.parts, ((B.card - 1).factorial : ℝ) := by
      refine Finset.prod_congr rfl fun B hB => ?_
      have hpos : 1 ≤ B.card := Finset.one_le_card.mpr (X.nonempty_of_mem_parts hB)
      have heq : (B.card : ℝ) = ((B.card - 1 : ℕ) : ℝ) + 1 := by
        have : B.card = (B.card - 1) + 1 := by omega
        conv_lhs => rw [this]
        push_cast; ring
      rw [heq, Real.Gamma_nat_eq_factorial]
    rw [hprod]
    push_cast
    ring
  rw [hMeven]
  have hN := Neven_formula hθ k
  have hfac : ((2 * k).factorial : ℝ) = Real.Gamma (2 * k + 1) := by
    have := Real.Gamma_nat_eq_factorial (2 * k)
    push_cast at this
    exact this.symm
  rw [hfac] at hN
  have hG2k1 : Real.Gamma (2 * (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hN' : Neven θ k = Real.Gamma (2 * (k : ℝ) + 1) *
      (Real.Gamma ((k : ℝ) + θ / 2) / (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (θ / 2))) := by
    rw [← hN, mul_div_cancel₀ _ hG2k1]
  rw [hN', add_comm θ (2 * (k : ℝ))]
  ring

end OMA.S_arxiv_1807_06564

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_06564.main := OMA.S_arxiv_1807_06564.w_main
