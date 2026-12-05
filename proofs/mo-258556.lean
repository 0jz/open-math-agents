import OMAStatements.S_mo_258556

namespace OMA.S_mo_258556

def Packing (n a b : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ F, S.card = a) ∧
  (∀ S ∈ F, ∀ U ∈ F, S ≠ U → b ≤ (symmDiff S U).card)

lemma exists_packing (n a b : ℕ) (hb : 0 < b) :
    ∃ F : Finset (Finset (Fin n)), Packing n a b F ∧
      ∀ U : Finset (Fin n), U.card = a → ∃ S ∈ F, (symmDiff U S).card < b := by
  classical
  let candidates := (Finset.univ : Finset (Finset (Finset (Fin n)))).filter (Packing n a b)
  have he : (∅ : Finset (Finset (Fin n))) ∈ candidates := by
    simp [candidates, Packing]
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, he⟩
  have hgood : Packing n a b F := (Finset.mem_filter.mp hF).2
  refine ⟨F, hgood, ?_⟩
  intro U hU
  by_cases hUF : U ∈ F
  · exact ⟨U, hUF, by simpa using hb⟩
  by_contra! hbad
  have hadd : Packing n a b (insert U F) := by
    constructor
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hXF
      · exact hU
      · exact hgood.1 X hXF
    · intro X hX Y hY hne
      rcases Finset.mem_insert.mp hX with hXU | hXF
      · subst X
        rcases Finset.mem_insert.mp hY with hYU | hYF
        · exact (hne hYU.symm).elim
        · exact hbad Y hYF
      · rcases Finset.mem_insert.mp hY with hYU | hYF
        · rw [hYU, symmDiff_comm]
          exact hbad X hXF
        · exact hgood.2 X hXF Y hYF hne
  have hmem : insert U F ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadd⟩
  have hle := hmax (insert U F) hmem
  rw [Finset.card_insert_of_notMem hUF] at hle
  omega

lemma distance_card {n : ℕ} (U S : Finset (Fin n)) (h : U.card = S.card) :
    (symmDiff U S).card = 2 * (U \ S).card := by
  change ((U \ S) ∪ (S \ U)).card = _
  have hd : Disjoint (U \ S) (S \ U) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  rw [Finset.card_union_of_disjoint hd, ← Finset.card_sdiff_comm h]
  omega

end OMA.S_mo_258556

open OMA.S_mo_258556

theorem OMA.solution : type_of% @OMA.S_mo_258556.main := by
  intro n a b c _ han hb h
  obtain ⟨F, hgood, hcover⟩ := exists_packing n a b hb
  refine ⟨F, hgood.1, hgood.2, ?_⟩
  intro T hT
  have hta := le_trans h (min_le_left a c)
  have htt := le_trans (le_trans h (min_le_right a c)) hT
  obtain ⟨R, hRT, hR⟩ := Finset.exists_subset_card_eq htt
  have hRa : R.card ≤ a := hR.le.trans hta
  have hau : a ≤ (Finset.univ : Finset (Fin n)).card := by simpa using han
  obtain ⟨U, hRU, _, hU⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ R) hRa hau
  obtain ⟨S, hSF, hdist⟩ := hcover U hU
  refine ⟨S, hSF, ?_⟩
  rw [distance_card U S (hU.trans (hgood.1 S hSF).symm)] at hdist
  have hdiff : (R \ S).card ≤ (U \ S).card := Finset.card_le_card (by
    intro x hx
    obtain ⟨hxR, hxS⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hRU hxR, hxS⟩)
  have hinter : (R ∩ S).card ≤ (S ∩ T).card := Finset.card_le_card (by
    intro x hx
    obtain ⟨hxR, hxS⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hxS, hRT hxR⟩)
  have hsplit := Finset.card_sdiff_add_card_inter R S
  omega
