import OMAStatements.S_mo_138682

open Set
open OMA.S_mo_138682

private lemma compatible_sInter {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (ℱ : Set (Set (Sigma X)))
    (hℱ : ∀ S ∈ ℱ, Compatible f S) : Compatible f (⋂₀ ℱ) := by
  refine ⟨fun i u => ?_, fun i j h x => ?_⟩
  · simp only [mem_sInter]
    exact ⟨fun hs x hx S hS => ((hℱ S hS).1 i u).mp (hs S hS) x hx,
      fun hx S hS => ((hℱ S hS).1 i u).mpr fun x hx' => hx x hx' S hS⟩
  · simp only [mem_sInter]
    exact ⟨fun hs S hS => ((hℱ S hS).2 i j h x).mp (hs S hS),
      fun hx S hS => ((hℱ S hS).2 i j h x).mpr (hx S hS)⟩

private lemma compatible_hull {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A : Set (Sigma X)) :
    Compatible f (hull f A) :=
  compatible_sInter f _ (fun _ hS => hS.2)

private lemma subset_hull {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A : Set (Sigma X)) :
    A ⊆ hull f A := by
  intro x hx S hS
  exact hS.1 hx

private lemma hull_subset_iff {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
    (f : ∀ i j, i ≤ j → sSupHom (X i) (X j)) (A S : Set (Sigma X)) (hS : Compatible f S) :
    hull f A ⊆ S ↔ A ⊆ S :=
  ⟨fun h => (subset_hull f A).trans h, fun h => sInter_subset_of_mem ⟨h, hS⟩⟩

private lemma closed_ext_of_subset_iff {I : Type} [Preorder I] {X : I → Type}
    [∀ i, CompleteLattice (X i)] {f : ∀ i j, i ≤ j → sSupHom (X i) (X j)}
    {S₁ S₂ : ClosedSets f} (h : ∀ T : ClosedSets f, S₁.val ⊆ T.val ↔ S₂.val ⊆ T.val) :
    S₁ = S₂ :=
  Subtype.ext (Subset.antisymm ((h S₂).mpr Subset.rfl) ((h S₁).mp Subset.rfl))

private lemma compatible_le_set {I : Type} [Preorder I] {X : I → Type}
    [∀ i, CompleteLattice (X i)] (f : ∀ i j, i ≤ j → sSupHom (X i) (X j))
    {Y : Type} [CompleteLattice Y] (g : ∀ i, sSupHom (X i) Y)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x) (y : Y) :
    Compatible f {p : Sigma X | g p.1 p.2 ≤ y} := by
  refine ⟨fun i u => ?_, fun i j h x => ?_⟩
  · change g i (sSup u) ≤ y ↔ ∀ x ∈ u, g i x ≤ y
    rw [map_sSup (g i), sSup_le_iff]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  · change g j (f i j h x) ≤ y ↔ g i x ≤ y
    rw [hg i j h x]

theorem OMA.solution : type_of% @OMA.S_mo_138682.main := by
  intro I _ X _ f
  let J : Set (ClosedSets f) → ClosedSets f := fun S =>
    ⟨hull f (⋃₀ (Subtype.val '' S)), compatible_hull f _⟩
  let e : ∀ i, X i → ClosedSets f := fun i x =>
    ⟨hull f {⟨i, x⟩}, compatible_hull f _⟩
  have hJ_spec : ∀ (A : Set (ClosedSets f)) (S : ClosedSets f),
      (J A).val ⊆ S.val ↔ ∀ T : ClosedSets f, T ∈ A → T.val ⊆ S.val := by
    intro A S
    change hull f (⋃₀ (Subtype.val '' A)) ⊆ S.val ↔ _
    rw [hull_subset_iff f _ S.val S.prop, sUnion_subset_iff]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨J, e, fun _ => rfl, hJ_spec, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i u
    refine closed_ext_of_subset_iff fun S => ?_
    rw [hJ_spec]
    change hull f {⟨i, sSup u⟩} ⊆ S.val ↔ ∀ T ∈ e i '' u, T.val ⊆ S.val
    rw [hull_subset_iff f _ S.val S.prop, singleton_subset_iff, (S.prop.1 i u)]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · change hull f {⟨i, x⟩} ⊆ S.val
      rw [hull_subset_iff f _ S.val S.prop, singleton_subset_iff]
      exact h x hx
    · have h1 := h x hx
      change hull f {⟨i, x⟩} ⊆ S.val at h1
      rw [hull_subset_iff f _ S.val S.prop, singleton_subset_iff] at h1
      exact h1
  · intro i j h x
    refine closed_ext_of_subset_iff fun S => ?_
    change hull f {⟨j, f i j h x⟩} ⊆ S.val ↔ hull f {⟨i, x⟩} ⊆ S.val
    rw [hull_subset_iff f _ S.val S.prop, hull_subset_iff f _ S.val S.prop,
      singleton_subset_iff, singleton_subset_iff]
    exact S.prop.2 i j h x
  · intro Y _ g hg
    let G : ClosedSets f → Y := fun S => sSup ((fun p : Sigma X => g p.1 p.2) '' S.val)
    have hGe : ∀ i x, G (e i x) = g i x := by
      intro i x
      refine le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        have hsub : (e i x).val ⊆ {q : Sigma X | g q.1 q.2 ≤ g i x} := by
          change hull f {⟨i, x⟩} ⊆ _
          rw [hull_subset_iff f _ _ (compatible_le_set f g hg (g i x)), singleton_subset_iff]
          exact le_rfl
        exact hsub hp
      · refine le_sSup ?_
        refine ⟨⟨i, x⟩, subset_hull f {⟨i, x⟩} (mem_singleton _), rfl⟩
    have hGJ : ∀ S, G (J S) = sSup (G '' S) := by
      intro S
      refine le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        have hsub : (J S).val ⊆ {q : Sigma X | g q.1 q.2 ≤ sSup (G '' S)} := by
          change hull f (⋃₀ (Subtype.val '' S)) ⊆ _
          rw [hull_subset_iff f _ _ (compatible_le_set f g hg (sSup (G '' S))), sUnion_subset_iff]
          rintro _ ⟨T, hT, rfl⟩ q hq
          exact le_trans (le_sSup (mem_image_of_mem (fun p : Sigma X => g p.1 p.2) hq))
            (le_sSup (mem_image_of_mem G hT))
        exact hsub hp
      · refine sSup_le ?_
        rintro _ ⟨T, hT, rfl⟩
        refine sSup_le ?_
        rintro _ ⟨p, hp, rfl⟩
        have hTJ : T.val ⊆ (J S).val := (hJ_spec S (J S)).mp Subset.rfl T hT
        exact le_sSup ⟨p, hTJ hp, rfl⟩
    refine ⟨G, ⟨hGJ, hGe⟩, ?_⟩
    rintro G' ⟨hG'J, hG'e⟩
    ext S
    have hS_eq : S = J ((fun p : Sigma X => e p.1 p.2) '' S.val) := by
      refine closed_ext_of_subset_iff fun T => ?_
      rw [hJ_spec]
      simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
      · change hull f {p} ⊆ T.val
        rw [hull_subset_iff f _ T.val T.prop, singleton_subset_iff]
        exact h hp
      · have hp' := h p hp
        change hull f {p} ⊆ T.val at hp'
        rw [hull_subset_iff f _ T.val T.prop, singleton_subset_iff] at hp'
        exact hp'
    conv_lhs => rw [hS_eq, hG'J]
    congr 1
    ext y
    simp only [mem_image, exists_exists_and_eq_and, hG'e]
