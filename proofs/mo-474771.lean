import OMAStatements.S_mo_474771
import Mathlib

open OMA.S_mo_474771 in
theorem OMA.solution : type_of% @OMA.S_mo_474771.main := by
  intro L _ _
  constructor
  · intro hE x y f g
    obtain ⟨h, hf, hg⟩ := hE x y f g
    have hx : h x = y := by
      apply le_antisymm
      · have := hf ⟨x, le_rfl⟩
        simp only at this
        rw [this]
        exact (f ⟨x, le_rfl⟩).2
      · have := hg ⟨x, le_rfl⟩
        simp only at this
        rw [this]
        exact (g ⟨x, le_rfl⟩).2
    have hx' : h.symm y = x := by rw [← hx]; simp
    let h' : Across x ≃o Across y :=
      { toFun := fun z => ⟨h z.1, by
          rw [← hx]
          exact ⟨fun hc => z.2.1 (h.le_iff_le.mp hc), fun hc => z.2.2 (h.le_iff_le.mp hc)⟩⟩
        invFun := fun z => ⟨h.symm z.1, by
          rw [← hx']
          exact ⟨fun hc => z.2.1 (h.symm.le_iff_le.mp hc),
            fun hc => z.2.2 (h.symm.le_iff_le.mp hc)⟩⟩
        left_inv := fun z => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (by simp)
        map_rel_iff' := by
          intro a b
          exact h.le_iff_le }
    refine ⟨h', fun z => ⟨?_, ?_⟩⟩
    · apply Subtype.ext
      have := hf (lowLabel x z)
      rw [← this]
      show h (z.1 ⊓ x) = h z.1 ⊓ y
      rw [map_inf, hx]
    · apply Subtype.ext
      have := hg (highLabel x z)
      rw [← this]
      show h (z.1 ⊔ x) = h z.1 ⊔ y
      rw [map_sup, hx]
  · intro hP x y f g
    obtain ⟨h, hh⟩ := hP x y f g
    have fx : f ⟨x, le_rfl⟩ = ⟨y, le_rfl⟩ := by
      apply le_antisymm
      · exact (f ⟨x, le_rfl⟩).2
      · rw [← f.symm_apply_le]
        exact (f.symm ⟨y, le_rfl⟩).2
    have gx : g ⟨x, le_rfl⟩ = ⟨y, le_rfl⟩ := by
      apply le_antisymm
      · rw [← g.le_symm_apply]
        exact (g.symm ⟨y, le_rfl⟩).2
      · exact (g ⟨x, le_rfl⟩).2
    -- key facts
    have kA : ∀ (a : Below x) (z : Across x), (f a).1 ≤ (h z).1 ↔ a.1 ≤ z.1 := by
      intro a z
      have h1 : a.1 ≤ z.1 ↔ a ≤ lowLabel x z := by
        show a.1 ≤ z.1 ↔ a.1 ≤ z.1 ⊓ x
        rw [le_inf_iff]
        exact ⟨fun hc => ⟨hc, a.2⟩, fun hc => hc.1⟩
      rw [h1, ← f.le_iff_le, (hh z).1]
      show (f a).1 ≤ (h z).1 ↔ (f a).1 ≤ (h z).1 ⊓ y
      rw [le_inf_iff]
      exact ⟨fun hc => ⟨hc, (f a).2⟩, fun hc => hc.1⟩
    have kB : ∀ (b : Above x) (z : Across x), (h z).1 ≤ (g b).1 ↔ z.1 ≤ b.1 := by
      intro b z
      have h1 : z.1 ≤ b.1 ↔ highLabel x z ≤ b := by
        show z.1 ≤ b.1 ↔ z.1 ⊔ x ≤ b.1
        rw [sup_le_iff]
        exact ⟨fun hc => ⟨hc, b.2⟩, fun hc => hc.1⟩
      rw [h1, ← g.le_iff_le, (hh z).2]
      show (h z).1 ≤ (g b).1 ↔ (h z).1 ⊔ y ≤ (g b).1
      rw [sup_le_iff]
      exact ⟨fun hc => ⟨hc, (g b).2⟩, fun hc => hc.1⟩
    classical
    let H : L → L := fun z =>
      if hz : z ≤ x then (f ⟨z, hz⟩).1
      else if hz' : x ≤ z then (g ⟨z, hz'⟩).1 else (h ⟨z, hz, hz'⟩).1
    have H1 : ∀ (z : L) (hz : z ≤ x), H z = (f ⟨z, hz⟩).1 := fun z hz => dif_pos hz
    have H2 : ∀ (z : L) (hz : ¬ z ≤ x) (hz' : x ≤ z), H z = (g ⟨z, hz'⟩).1 := fun z hz hz' => by
      show (if hz : z ≤ x then (f ⟨z, hz⟩).1
        else if hz' : x ≤ z then (g ⟨z, hz'⟩).1 else (h ⟨z, hz, hz'⟩).1) = _
      rw [dif_neg hz, dif_pos hz']
    have H3 : ∀ (z : L) (hz : ¬ z ≤ x) (hz' : ¬ x ≤ z), H z = (h ⟨z, hz, hz'⟩).1 :=
      fun z hz hz' => by
      show (if hz : z ≤ x then (f ⟨z, hz⟩).1
        else if hz' : x ≤ z then (g ⟨z, hz'⟩).1 else (h ⟨z, hz, hz'⟩).1) = _
      rw [dif_neg hz, dif_neg hz']
    -- g b ≤ y iff b ≤ x
    have gle : ∀ b : Above x, (g b).1 ≤ y ↔ b.1 ≤ x := by
      intro b
      have : (g b).1 ≤ y ↔ g b ≤ g ⟨x, le_rfl⟩ := by rw [gx]; rfl
      rw [this, g.le_iff_le]; rfl
    have fle : ∀ a : Below x, y ≤ (f a).1 ↔ x ≤ a.1 := by
      intro a
      have : y ≤ (f a).1 ↔ f ⟨x, le_rfl⟩ ≤ f a := by rw [fx]; rfl
      rw [this, f.le_iff_le]; rfl
    have hemb : ∀ a b : L, H a ≤ H b ↔ a ≤ b := by
      intro a b
      by_cases ha : a ≤ x
      · by_cases hb : b ≤ x
        · rw [H1 a ha, H1 b hb]
          exact f.le_iff_le
        · by_cases hb' : x ≤ b
          · rw [H1 a ha, H2 b hb hb']
            exact ⟨fun _ => le_trans ha hb',
              fun _ => le_trans (f ⟨a, ha⟩).2 (g ⟨b, hb'⟩).2⟩
          · rw [H1 a ha, H3 b hb hb']
            exact kA ⟨a, ha⟩ ⟨b, hb, hb'⟩
      · by_cases ha' : x ≤ a
        · by_cases hb : b ≤ x
          · rw [H2 a ha ha', H1 b hb]
            constructor
            · intro hc
              exact absurd ((gle ⟨a, ha'⟩).mp (le_trans hc (f ⟨b, hb⟩).2)) ha
            · intro hc
              exact absurd (le_trans hc hb) ha
          · by_cases hb' : x ≤ b
            · rw [H2 a ha ha', H2 b hb hb']
              exact g.le_iff_le
            · rw [H2 a ha ha', H3 b hb hb']
              constructor
              · intro hc
                exact absurd (le_trans (g ⟨a, ha'⟩).2 hc) (h ⟨b, hb, hb'⟩).2.2
              · intro hc
                exact absurd (le_trans ha' hc) hb'
        · by_cases hb : b ≤ x
          · rw [H3 a ha ha', H1 b hb]
            constructor
            · intro hc
              exact absurd (le_trans hc (f ⟨b, hb⟩).2) (h ⟨a, ha, ha'⟩).2.1
            · intro hc
              exact absurd (le_trans hc hb) ha
          · by_cases hb' : x ≤ b
            · rw [H3 a ha ha', H2 b hb hb']
              exact kB ⟨b, hb'⟩ ⟨a, ha, ha'⟩
            · rw [H3 a ha ha', H3 b hb hb']
              exact h.le_iff_le
    have hsurj : Function.Surjective H := by
      intro w
      by_cases hw : w ≤ y
      · refine ⟨(f.symm ⟨w, hw⟩).1, ?_⟩
        rw [H1 _ (f.symm ⟨w, hw⟩).2]
        simp
      · by_cases hw' : y ≤ w
        · refine ⟨(g.symm ⟨w, hw'⟩).1, ?_⟩
          have hn : ¬ (g.symm ⟨w, hw'⟩).1 ≤ x := by
            intro hc
            have := (gle (g.symm ⟨w, hw'⟩)).mpr hc
            simp at this
            exact hw this
          rw [H2 _ hn (g.symm ⟨w, hw'⟩).2]
          simp
        · refine ⟨(h.symm ⟨w, hw, hw'⟩).1, ?_⟩
          rw [H3 _ (h.symm ⟨w, hw, hw'⟩).2.1 (h.symm ⟨w, hw, hw'⟩).2.2]
          simp
    have hinj : Function.Injective H := by
      intro a b hab
      exact le_antisymm ((hemb a b).mp hab.le) ((hemb b a).mp hab.ge)
    let Hiso : L ≃o L :=
      { toFun := H
        invFun := Function.surjInv hsurj
        left_inv := Function.leftInverse_surjInv ⟨hinj, hsurj⟩
        right_inv := Function.rightInverse_surjInv hsurj
        map_rel_iff' := by
          intro a b
          exact hemb a b }
    refine ⟨Hiso, fun a => H1 a.1 a.2, fun b => ?_⟩
    show H b.1 = (g b).1
    by_cases hb : b.1 ≤ x
    · have hbx : b = ⟨x, le_rfl⟩ := Subtype.ext (le_antisymm hb b.2)
      rw [hbx, gx]
      show H x = y
      rw [H1 x le_rfl, fx]
    · exact H2 b.1 hb b.2
