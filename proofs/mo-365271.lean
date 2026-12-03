import OMAStatements.S_mo_365271
import Mathlib
open CategoryTheory OMA.S_mo_365271

private def arrow {C : Type} [SmallCategory C] {a b : C} (n : ev a ⟶ ev b) : a ⟶ b := n.app (coyoneda.obj (Opposite.op a)) (𝟙 a)

private lemma arrow_spec {C : Type} [SmallCategory C] {a b : C} (n : ev a ⟶ ev b) (X : C ⥤ Type) : X.map (arrow n) = n.app X := by
  ext x
  let t : coyoneda.obj (Opposite.op a) ⟶ X := (coyonedaEquiv).symm x
  have h := congr($(n.naturality t) (𝟙 a))
  simpa [t, arrow, coyonedaEquiv] using h.symm

private lemma detected {C : Type} [SmallCategory C] {a b : C} {f g : a ⟶ b} (h : ∀ X : C ⥤ Type, X.map f = X.map g) : f = g := by
  simpa using congr($(h (coyoneda.obj (Opposite.op a))) (𝟙 a))

theorem OMA.solution : type_of% @OMA.S_mo_365271.main := by
  intro C D _ _ F _
  constructor
  · rintro ⟨f, ⟨e⟩⟩ d
    exact ⟨f.obj d, ⟨Functor.isoWhiskerRight e (ev d)⟩⟩
  · intro h
    classical
    choose c hc using h
    let e (d : D) := (hc d).some
    let n {d d' : D} (k : d ⟶ d') : ev (c d) ⟶ ev (c d') := (e d).inv ≫ Functor.whiskerLeft F ((evaluation D Type).map k) ≫ (e d').hom
    have hn {d d' : D} (k : d ⟶ d') (X : C ⥤ Type) : X.map (arrow (n k)) = (e d).inv.app X ≫ (F.obj X).map k ≫ (e d').hom.app X := arrow_spec _ _
    let f : D ⥤ C := { obj := c, map := fun k => arrow (n k), map_id := fun d => detected (fun X => by rw [hn]; simp), map_comp := fun k l => detected (fun X => by rw [Functor.map_comp, hn, hn, hn, Functor.map_comp]; simp [Category.assoc]) }
    refine ⟨f, ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun d => (e d).app X) ?_) ?_⟩⟩
    · intro d d' k
      change _ = _ ≫ X.map (arrow (n k))
      rw [hn]
      simp
    · intro X Y t
      apply NatTrans.ext
      funext d
      exact (e d).hom.naturality t
