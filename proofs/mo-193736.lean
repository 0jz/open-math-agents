import OMAStatements.S_mo_193736

open CategoryTheory CategoryTheory.Limits

lemma OMA.sameCoforkFiber {C : Type*} [Category C] {A X Y Z : C}
    {a b : A ⟶ X} {p : X ⟶ Y} {q : X ⟶ Z}
    {hp : a ≫ p = b ≫ p} {hq : a ≫ q = b ≫ q}
    (cp : IsColimit (Cofork.ofπ p hp)) (cq : IsColimit (Cofork.ofπ q hq)) :
    ∃ f : Y ⟶ Z, ∀ {T : C} (y : T ⟶ Y) (x : T ⟶ X),
      x ≫ p = y ↔ x ≫ q = y ≫ f := by
  let f : Y ⟶ Z := Cofork.IsColimit.desc cp q hq
  let g : Z ⟶ Y := Cofork.IsColimit.desc cq p hp
  have hf : p ≫ f = q := Cofork.IsColimit.π_desc' cp q hq
  have hg : q ≫ g = p := Cofork.IsColimit.π_desc' cq p hp
  have hfg : f ≫ g = 𝟙 Y := by
    apply Cofork.IsColimit.hom_ext cp
    change p ≫ (f ≫ g) = p ≫ 𝟙 Y
    rw [← Category.assoc, hf, hg, Category.comp_id]
  refine ⟨f, ?_⟩
  intro T y x
  constructor
  · intro h
    rw [← hf, ← Category.assoc, h]
  · intro h
    simpa only [Category.assoc, hg, hfg, Category.comp_id] using
      congrArg (fun k => k ≫ g) h

theorem OMA.solution : type_of% @OMA.S_mo_193736.main := by
  intro S G X _ _ hex Y π hπ
  obtain ⟨Z, τ, hτcat, horbit⟩ := hex
  obtain ⟨hπeq, ⟨cπ⟩⟩ := hπ
  obtain ⟨hτeq, ⟨cτ⟩⟩ := hτcat
  obtain ⟨f, hf⟩ := OMA.sameCoforkFiber cπ cτ
  refine ⟨⟨hπeq, ⟨cπ⟩⟩, ?_⟩
  intro K _ _ s y
  obtain ⟨x, hx⟩ := horbit K s (y ≫ f)
  refine ⟨x, ?_⟩
  rw [← hx]
  apply Set.ext
  intro x'
  exact hf y x'
