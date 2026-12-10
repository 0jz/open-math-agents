import OMAStatements.S_mo_154699

open OMA.S_mo_154699

theorem OMA.solution : type_of% @OMA.S_mo_154699.main := by
  intro X Y f
  refine ⟨?_, ?_, ?_⟩
  · intro F G
    refine ⟨⟨{
        toFun := fun g x z => g (f x) ⟨⟨x, rfl⟩, z⟩
        invFun := fun h y ⟨⟨x, hx⟩, z⟩ => hx ▸ h x z
        left_inv := by intro g; funext y z; obtain ⟨⟨x, rfl⟩, a⟩ := z; rfl
        right_inv := fun _ => rfl }⟩, ⟨{
        toFun := fun h y g ⟨x, hx⟩ => h x (hx.symm ▸ g)
        invFun := fun h x g => h (f x) g ⟨x, rfl⟩
        left_inv := fun _ => rfl
        right_inv := by intro h; funext y g z; obtain ⟨x, rfl⟩ := z; rfl }⟩⟩
  · intro F
    constructor
    · ext y
      exact ⟨fun ⟨⟨⟨x, hx⟩, z⟩⟩ => ⟨x, ⟨z⟩, hx⟩, fun ⟨x, ⟨z⟩, hx⟩ => ⟨⟨⟨x, hx⟩, z⟩⟩⟩
    · ext y
      constructor
      · rintro ⟨g⟩ x hx
        exact ⟨g ⟨x, hx⟩⟩
      · intro h
        exact ⟨fun x => (h x.val x.property).some⟩
  · intro _ _ _ U V
    constructor
    · constructor
      · intro h
        apply interior_maximal _ V.isOpen
        intro y hy x hx
        subst hx
        exact h hy
      · intro h x hx
        exact interior_subset (h hx) x rfl
    · intro hf
      exact ⟨hf _ U.isOpen, Set.image_subset_iff⟩
