import OMAStatements.S_mo_301448

open OMA.S_mo_301448

lemma OMA.gridCount {A : Type*} [Fintype A] [DecidableEq A] (f g : A → ℤ)
    (hf : ∃ a b, f a ≠ f b) (hg : ∃ c d, g c ≠ g d) :
    2 * Fintype.card A - 2 ≤
      (Finset.univ.filter (fun z : A × A => f z.1 + g z.2 ≠ 0)).card := by
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨c,d,hcd⟩ := hg
  let S := Finset.univ.filter (fun z : A × A => f z.1 + g z.2 ≠ 0)
  let T := S.filter (fun z => z.1 = a ∨ z.1 = b)
  let U := S.filter (fun z => ¬ (z.1 = a ∨ z.1 = b))
  have hT : Finset.univ ⊆ T.image Prod.snd := by
    intro y _
    by_cases h : f a + g y = 0
    · have hn : f b + g y ≠ 0 := by
        intro he
        exact hab (add_right_cancel (h.trans he.symm))
      exact Finset.mem_image.mpr ⟨(b,y), by simp [T,S,hn], rfl⟩
    · exact Finset.mem_image.mpr ⟨(a,y), by simp [T,S,h], rfl⟩
  have hU : (Finset.univ.erase a).erase b ⊆ U.image Prod.fst := by
    intro x hx
    obtain ⟨hxb,hxa⟩ := Finset.mem_erase.mp hx
    have hxa := (Finset.mem_erase.mp hxa).1
    by_cases h : f x + g c = 0
    · have hn : f x + g d ≠ 0 := by
        intro he
        exact hcd (add_left_cancel (h.trans he.symm))
      exact Finset.mem_image.mpr ⟨(x,d), by simp [U,S,hn,hxa,hxb], rfl⟩
    · exact Finset.mem_image.mpr ⟨(x,c), by simp [U,S,h,hxa,hxb], rfl⟩
  have ht := (Finset.card_le_card hT).trans Finset.card_image_le
  have hu := (Finset.card_le_card hU).trans Finset.card_image_le
  have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr
    ⟨fun h => hab (congrArg f h.symm), Finset.mem_univ _⟩
  rw [Finset.card_univ] at ht
  rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ] at hu
  have hs : T.card + U.card = S.card := Finset.card_filter_add_card_filter_not _
  change 2 * Fintype.card A - 2 ≤ S.card
  omega

lemma OMA.labelPairSurjective (p : ℕ) [Fact p.Prime] (a b : ZMod p × ZMod p)
    (h : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    Function.Surjective (fun x => (lineIdx p a x, lineIdx p b x)) := by
  rintro ⟨s,t⟩
  let c := (a.1 * b.2 - a.2 * b.1)⁻¹
  have hc : c * (a.1 * b.2 - a.2 * b.1) = 1 := inv_mul_cancel₀ h
  refine ⟨(c * (a.1 * t - b.1 * s), c * (a.2 * t - b.2 * s)), Prod.ext ?_ ?_⟩
  · dsimp [lineIdx]
    linear_combination s * hc
  · dsimp [lineIdx]
    linear_combination t * hc

theorem OMA.solution : type_of% @OMA.S_mo_301448.main := by
  intro p hp _ a b hab f g hf hg
  let L (x : ZMod p × ZMod p) := (lineIdx p a x, lineIdx p b x)
  let S := Finset.univ.filter (fun x => f (L x).1 + g (L x).2 ≠ 0)
  let T := Finset.univ.filter (fun z : ZMod p × ZMod p => f z.1 + g z.2 ≠ 0)
  have hsub : T ⊆ S.image L := by
    intro z hz
    obtain ⟨x, hx⟩ := OMA.labelPairSurjective p a b hab z
    change L x = z at hx
    have hn := (Finset.mem_filter.mp hz).2
    exact Finset.mem_image.mpr ⟨x, by simp [S,hx,hn], hx⟩
  have h := OMA.gridCount f g hf hg
  rw [ZMod.card] at h
  exact h.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)