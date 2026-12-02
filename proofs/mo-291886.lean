import OMAStatements.S_mo_291886

open OMA.S_mo_291886

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have part1 : ∀ f ∈ coveringLabelings G, ∃ C : SimpleGraph (Set.range f),
      (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
      IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨⟨a0, b0, hab0, hfab0⟩, h2, h3⟩ := hf
    let C : SimpleGraph (Set.range f) :=
      { Adj := fun x y => quotientAdj G f x.val y.val
        symm := ⟨fun x y (h : quotientAdj G f x.val y.val) => by
          obtain ⟨a, b, hab, ha, hb⟩ := h
          exact ⟨b, a, hab.symm, hb, ha⟩⟩
        loopless := ⟨fun x (h : quotientAdj G f x.val x.val) => by
          obtain ⟨a, b, hab, ha, hb⟩ := h
          exact h2 a b hab (ha.trans hb.symm)⟩ }
    refine ⟨C, fun x y => Iff.rfl, ⟨?_, ?_, ?_⟩, fun hinj => hab0 (hinj hfab0)⟩
    · rintro ⟨x, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro a b hab
      exact ⟨a, b, hab, rfl, rfl⟩
    · intro a y hy
      obtain ⟨w, hw, hfw, huniq⟩ := h3 a y.val hy
      exact ⟨w, hw, Subtype.ext hfw, fun t ht hft => huniq t ht (congrArg Subtype.val hft)⟩
  refine ⟨part1, ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨C, -, hC, hni⟩ := part1 f hf
    exact ⟨Set.range f, C, _, hC, fun hinj => hni (fun a b h => hinj (Subtype.ext h))⟩
  · rintro ⟨V, C, g, ⟨hsurj, hadj, hlift⟩, hni⟩
    simp only [Function.Injective] at hni
    push Not at hni
    obtain ⟨a0, b0, hg0, hne0⟩ := hni
    have : Nonempty (Fin n) := ⟨a0⟩
    obtain ⟨f, hfdef⟩ : ∃ f : Fin n → Fin n, f = fun a => Function.invFun g (g a) :=
      ⟨_, rfl⟩
    have hfg : ∀ a, g (f a) = g a := fun a => by
      rw [hfdef]; exact Function.invFun_eq ⟨a, rfl⟩
    have hf : ∀ a b, f a = f b ↔ g a = g b := fun a b =>
      ⟨fun h => by rw [← hfg a, ← hfg b, h], fun h => by rw [hfdef]; simp only [h]⟩
    refine ⟨f, ?_⟩
    simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨a0, b0, hne0, (hf _ _).2 hg0⟩, ?_, ?_⟩
    · intro a b hab hfab
      have := hadj a b hab
      rw [(hf a b).1 hfab] at this
      exact C.irrefl this
    · rintro a y ⟨a', b', hab', ha', hb'⟩
      have hc : C.Adj (g a) (g b') := by
        rw [← (hf a' a).1 ha']
        exact hadj a' b' hab'
      obtain ⟨w, hw, hgw, huniq⟩ := hlift a (g b') hc
      refine ⟨w, hw, ?_, fun t ht hft => huniq t ht ?_⟩
      · rw [← hb']
        exact (hf w b').2 hgw
      · exact (hf t b').1 (hft.trans hb'.symm)
