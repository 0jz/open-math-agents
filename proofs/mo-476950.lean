import OMAStatements.S_mo_476950

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hff hgg hfg p
  have hf : ∀ x, f (f x) = f x := fun x => congrArg (fun h : sSupHom X X => h x) hff
  have hg : ∀ x, g (g x) = g x := fun x => congrArg (fun h : sSupHom X X => h x) hgg
  have hc : ∀ x, f (g x) = g (f x) := fun x => congrArg (fun h : sSupHom X X => h x) hfg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [p, sSupHom.comp_apply]
    rw [hc x, hg, ← hc x, hf]
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      simp only [p, sSupHom.comp_apply, Set.mem_ofPred_eq]
      exact ⟨hf _, by rw [← hc (g x), hg]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨y, by simp only [p, sSupHom.comp_apply]; rw [h2, h1]⟩
  · ext x
    simp only [p, sSupHom.comp_apply]
    rw [← hc x, hf]
  · ext x
    simp only [p, sSupHom.comp_apply]
    rw [hg]
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      have e1 : ∀ x, q (f x) = q x := fun x => congrArg (fun h : sSupHom X Y => h x) h1
      have e2 : ∀ x, q (g x) = q x := fun x => congrArg (fun h : sSupHom X Y => h x) h2
      ext x
      simp only [p, sSupHom.comp_apply]
      rw [e1, e2]
    · intro h
      have hp : ∀ x, q (f (g x)) = q x := fun x => congrArg (fun h : sSupHom X Y => h x) h
      refine ⟨?_, ?_⟩
      · ext x
        simp only [sSupHom.comp_apply]
        rw [← hp (f x), ← hc x, hf, hp]
      · ext x
        simp only [sSupHom.comp_apply]
        rw [← hp (g x), hg, hp]
