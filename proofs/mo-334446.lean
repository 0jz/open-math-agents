import OMAStatements.S_mo_334446
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  classical
  intro f₁ f₂ hf₂
  constructor
  · rintro ⟨g, hg0, hg1, hmono, heq⟩ S
    refine ⟨g, hg0, hg1, ?_, fun x hx => heq x⟩
    intro a ha b hb hab
    exact hmono hab
  · intro h
    let T (p : unitInterval × unitInterval) : Set (unitInterval → unitInterval) :=
      {g | g 0 = 0 ∧ g 1 = 1 ∧ f₂ (g p.1) = f₁ p.1 ∧ (p.1 ≤ p.2 → g p.1 ≤ g p.2)}
    have hc (p) : IsClosed (T p) := by
      dsimp [T]
      have h0 : IsClosed {g : unitInterval → unitInterval | g 0 = 0} :=
        isClosed_eq (continuous_apply 0) continuous_const
      have h1 : IsClosed {g : unitInterval → unitInterval | g 1 = 1} :=
        isClosed_eq (continuous_apply 1) continuous_const
      have he : IsClosed {g : unitInterval → unitInterval | f₂ (g p.1) = f₁ p.1} :=
        isClosed_eq (hf₂.comp (continuous_apply _)) continuous_const
      by_cases hp : p.1 ≤ p.2
      · simp only [hp, true_implies]
        exact h0.and (h1.and (he.and (isClosed_le (continuous_apply _) (continuous_apply _))))
      · simpa [hp] using h0.and (h1.and he)
    obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty hc (by
      intro s
      let S := s.image Prod.fst ∪ s.image Prod.snd
      obtain ⟨g, h0, h1, hm, he⟩ := h S
      refine ⟨g, Set.mem_iInter₂.mpr ?_⟩
      intro p hp
      have ha : p.1 ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      have hb : p.2 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
      exact ⟨h0, h1, he _ ha, hm ha hb⟩)
    have H := Set.mem_iInter.mp hg
    exact ⟨g, (H (0,0)).1, (H (0,0)).2.1, fun {a b} hab => (H (a,b)).2.2.2 hab, fun x => (H (x,x)).2.2.1⟩
