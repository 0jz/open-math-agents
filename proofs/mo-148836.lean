import OMAStatements.S_mo_148836
import Mathlib
open CategoryTheory Opposite OMA.S_mo_148836
universe u
variable (C : Type u) [SmallCategory C]
private def emb : C ⥤ KaroubiEnvelope C := ObjectProperty.lift _ yoneda (fun c => ⟨c, ⟨Retract.refl _⟩⟩)
private abbrev res := (Functor.whiskeringLeft _ _ (Type u)).obj (emb C).op
private abbrev extF : (Cᵒᵖ ⥤ Type u) ⥤ ((KaroubiEnvelope C)ᵒᵖ ⥤ Type u) := yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι _).op
private def coun (P : Cᵒᵖ ⥤ Type u) : (res C).obj ((extF C).obj P) ≅ P := NatIso.ofComponents (fun _ => yonedaEquiv.toIso) (by intro a b f; ext x; exact (yonedaEquiv_naturality x f.unop).symm)
private lemma rex (P : (KaroubiEnvelope C)ᵒᵖ) : ∃ c, Nonempty (Retract P ((emb C).op.obj c)) := by
 obtain ⟨c, ⟨r⟩⟩ := P.unop.property
 exact ⟨op c, ⟨{ i := (ObjectProperty.homMk r.r).op, r := (ObjectProperty.homMk r.i).op, retract := by apply Quiver.Hom.unop_inj; ext1; exact r.retract }⟩⟩
private lemma restriction {A B : Type*} [Category A] [Category B] (J : A ⥤ B) [J.Full] (h : ∀ b, ∃ a, Nonempty (Retract b (J.obj a))) {D : Type*} [Category D] (F G : B ⥤ D) : Function.Bijective (((Functor.whiskeringLeft A B D).obj J).map (X := F) (Y := G)) := by
 classical
 choose a r using h
 let s := fun b => (r b).some
 constructor
 · intro f g e
   apply NatTrans.ext; funext b
   have eq := NatTrans.congr_app e (a b)
   change f.app _ = g.app _ at eq
   calc
    _ = F.map (s b).i ≫ f.app _ ≫ G.map (s b).r := by rw [← Category.assoc, f.naturality, Category.assoc, ← G.map_comp]; simp
    _ = _ := by rw [eq, ← Category.assoc, g.naturality, Category.assoc, ← G.map_comp]; simp
 · intro t
   let p (b) := F.map (s b).i ≫ t.app (a b) ≫ G.map (s b).r
   have aux {x y} (k : J.obj x ⟶ J.obj y) : F.map k ≫ t.app y = t.app x ≫ G.map k := by simpa using t.naturality (J.preimage k)
   refine ⟨{ app := p, naturality := ?_ }, ?_⟩
   · intro x y f
     have eq := congrArg (fun z => F.map (s x).i ≫ z ≫ G.map (s y).r) (aux ((s x).r ≫ f ≫ (s y).i))
     simpa [p, Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp] using eq
   · apply NatTrans.ext; funext x
     change F.map _ ≫ t.app _ ≫ G.map _ = _
     rw [← Category.assoc, aux, Category.assoc, ← G.map_comp]; simp
theorem OMA.solution : type_of% @OMA.S_mo_148836.main := by
 intro C h
 letI : (emb C).Full := by unfold emb; infer_instance
 haveI : (res C).Full := ⟨fun {X Y} => (restriction (emb C).op (rex C) X Y).2⟩
 haveI : (res C).Faithful := ⟨fun {X Y} => (restriction (emb C).op (rex C) X Y).1⟩
 haveI : (res C).EssSurj := ⟨fun P => ⟨(extF C).obj P, ⟨coun C P⟩⟩⟩
 haveI : (res C).IsEquivalence := {}
 exact ⟨(res C).asEquivalence⟩
