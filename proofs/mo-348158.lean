import OMAStatements.S_mo_348158

open OMA.S_mo_348158

theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  intro n V _ G _
  constructor
  · rintro ⟨f, hf⟩
    let color : EdgeColoring G n := fun u v h => ((hf u v).mp h).exists.choose
    have hspec : ∀ u v (h : G.Adj u v), f u (color h) ≠ f v (color h) :=
      fun u v h => ((hf u v).mp h).exists.choose_spec
    have huniq : ∀ u v (h : G.Adj u v) j, f u j ≠ f v j → j = color h :=
      fun u v h j hj => ((hf u v).mp h).unique hj (hspec u v h)
    have key : ∀ i u v, (deleteColor color i).r u v → f u i = f v i := by
      intro i u v hr
      induction hr with
      | rel a b hab =>
        obtain ⟨h, hne⟩ := hab
        by_contra hc
        exact hne (huniq a b h i hc).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    refine ⟨color, ?_, ?_, ?_⟩
    · intro u v h
      have h1 := hspec v u h.symm
      exact huniq u v h _ (fun e => h1 e.symm)
    · intro u v hall
      exact f.injective (funext fun i => key i u v (hall i))
    · intro u v
      constructor
      · intro h
        refine ⟨color h, fun hr => hspec u v h (key _ u v hr), fun j hj => ?_⟩
        by_contra hne
        exact hj (Relation.EqvGen.rel _ _ ⟨h, fun e => hne e.symm⟩)
      · rintro ⟨i, hi, hiu⟩
        refine (hf u v).mpr ⟨i, ?_, ?_⟩
        · intro heq
          have huv : u = v := by
            apply f.injective
            funext j
            by_cases hji : j = i
            · subst hji; exact heq
            · exact key j u v (by
                by_contra hnr
                exact hji (hiu j hnr))
          subst huv
          exact hi (Relation.EqvGen.refl _)
        · intro j hj
          by_contra hji
          exact hj (key j u v (by
            by_contra hnr
            exact hji (hiu j hnr)))
  · rintro ⟨color, _, hsep, hadj⟩
    let e : ∀ i : Fin n, Quotient (deleteColor color i) ≃ Fin (Nat.card (Quotient (deleteColor color i))) :=
      fun i => Finite.equivFin _
    let F : V → Fin n → ℕ := fun u i => ((e i (Quotient.mk _ u) : Fin _) : ℕ)
    have hF : ∀ u v i, F u i = F v i ↔ (deleteColor color i).r u v := by
      intro u v i
      simp only [F, Fin.val_inj, (e i).injective.eq_iff]
      exact Quotient.eq
    refine ⟨⟨F, fun u v h => hsep u v fun i => (hF u v i).mp (congrFun h i)⟩, fun u v => ?_⟩
    rw [hadj u v]
    show (∃! i, ¬(deleteColor color i).r u v) ↔ ∃! i, ¬F u i = F v i
    simp only [hF]
