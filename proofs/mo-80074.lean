import OMAStatements.S_mo_80074
import Mathlib

namespace OMA.W229

open CategoryTheory

inductive Ob : Type
  | A | B | C | D

inductive Hm : Ob → Ob → Type
  | id (X : Ob) : Hm X X
  | a : Hm .A .B
  | f : Hm .B .C
  | g : Hm .B .C
  | c : Hm .A .C
  | h : Hm .C .D
  | e : Hm .B .D
  | d : Hm .A .D

def Hm.comp : {X Y Z : Ob} → Hm X Y → Hm Y Z → Hm X Z
  | _, _, _, .id _, k => k
  | _, _, _, k, .id _ => k
  | _, _, _, .a, .f => .c
  | _, _, _, .a, .g => .c
  | _, _, _, .a, .e => .d
  | _, _, _, .f, .h => .e
  | _, _, _, .g, .h => .e
  | _, _, _, .c, .h => .d

instance cat : SmallCategory Ob where
  Hom := Hm
  id := Hm.id
  comp := Hm.comp
  id_comp := by intro X Y k; rfl
  comp_id := by intro X Y k; cases k <;> rfl
  assoc := by
    intro W X Y Z k l m
    cases k <;> cases l <;> cases m <;> rfl

def Fo : Ob → Type
  | .A => Unit
  | .B => Bool
  | .C => Unit
  | .D => Empty

def Fm : {X Y : Ob} → Hm X Y → Fo Y → Fo X
  | _, _, .id _ => fun x => x
  | _, _, .a => fun _ => ()
  | _, _, .f => fun _ => false
  | _, _, .g => fun _ => true
  | _, _, .c => fun _ => ()
  | _, _, .h => fun x => Empty.elim x
  | _, _, .e => fun x => Empty.elim x
  | _, _, .d => fun x => Empty.elim x

theorem Fm_comp {X Y Z : Ob} (k : Hm X Y) (l : Hm Y Z) (x : Fo Z) :
    Fm (Hm.comp k l) x = Fm k (Fm l x) := by
  cases k <;> cases l <;> first | rfl | exact Empty.elim x

def F : Obᵒᵖ ⥤ Type where
  obj X := Fo X.unop
  map k := TypeCat.ofHom (Fm k.unop)
  map_id := by intro X; rfl
  map_comp := by
    intro X Y Z k l
    ext x
    exact Fm_comp l.unop k.unop x

def Go : Ob → Type
  | .D => Empty
  | _ => Unit

def Gm : {X Y : Ob} → Hm X Y → Go Y → Go X
  | _, _, .id _ => fun x => x
  | _, _, .a => fun _ => ()
  | _, _, .f => fun _ => ()
  | _, _, .g => fun _ => ()
  | _, _, .c => fun _ => ()
  | _, _, .h => fun x => Empty.elim x
  | _, _, .e => fun x => Empty.elim x
  | _, _, .d => fun x => Empty.elim x

theorem Gm_comp {X Y Z : Ob} (k : Hm X Y) (l : Hm Y Z) (x : Go Z) :
    Gm (Hm.comp k l) x = Gm k (Gm l x) := by
  cases k <;> cases l <;> first | rfl | exact Empty.elim x

def G : Obᵒᵖ ⥤ Type where
  obj X := Go X.unop
  map k := TypeCat.ofHom (Gm k.unop)
  map_id := by intro X; rfl
  map_comp := by
    intro X Y Z k l
    ext x
    exact Gm_comp l.unop k.unop x

def etaApp : (X : Ob) → Fo X → Go X
  | .A => fun _ => ()
  | .B => fun _ => ()
  | .C => fun _ => ()
  | .D => fun x => x

theorem eta_nat {X Y : Ob} (l : Hm Y X) (x : Fo X) :
    etaApp Y (Fm l x) = Gm l (etaApp X x) := by
  cases l <;> first | rfl | exact Empty.elim x

def eta : F ⟶ G where
  app X := TypeCat.ofHom (etaApp X.unop)
  naturality := by
    intro X Y k
    rcases X with ⟨X⟩
    rcases Y with ⟨Y⟩
    ext x
    exact eta_nat k.unop x

def cov : Bool → Bool → (X : Ob) → Sieve X → Prop
  | _, _, .A, S => S.arrows (Hm.id .A)
  | true, _, .B, S => S.arrows (Hm.a : Ob.A ⟶ Ob.B)
  | false, _, .B, S => S.arrows (Hm.id .B)
  | _, _, .C, S => S.arrows (Hm.id .C)
  | _, true, .D, S => S.arrows Hm.h
  | _, false, .D, S => S.arrows (Hm.id .D)

theorem all_of_id {X : Ob} (S : Sieve X) (hS : S.arrows (Hm.id X)) {Y : Ob} (k : Y ⟶ X) :
    S.arrows k := by
  have := S.downward_closed hS k
  have e : (k ≫ Hm.id X : Y ⟶ X) = k := Category.comp_id k
  rwa [e] at this

theorem cov_pb (pB pD : Bool) {X Y : Ob} (S : Sieve X) (k : Hm Y X) (hS : cov pB pD X S) :
    cov pB pD Y (S.pullback (k : Y ⟶ X)) := by
  cases k
  · rw [show (Hm.id X : X ⟶ X) = 𝟙 X from rfl, Sieve.pullback_id]; exact hS
  all_goals cases pB <;> cases pD <;> simp only [cov, Sieve.pullback_apply] at hS ⊢ <;>
    first
    | exact all_of_id _ hS _
    | exact hS
    | exact S.downward_closed hS _
    | exact S.downward_closed hS (Hm.f : Ob.B ⟶ Ob.C)
    | exact S.downward_closed hS (Hm.c : Ob.A ⟶ Ob.C)

def top (pB pD : Bool) : GrothendieckTopology Ob where
  sieves X := {S | cov pB pD X S}
  top_mem' := by
    intro X; cases X <;> cases pB <;> cases pD <;> simp [cov]
  pullback_stable' := by
    intro X Y S k hS
    exact cov_pb pB pD S k hS
  transitive' := by
    intro X S hS R hR
    cases X <;> cases pB <;> cases pD <;> simp only [cov, Set.mem_ofPred_eq] at hS hR ⊢ <;>
      first
      | exact hR hS
      | skip

abbrev J1 : GrothendieckTopology Ob := top false true
abbrev J2 : GrothendieckTopology Ob := top true false
abbrev K : GrothendieckTopology Ob := top true true

theorem J1_le : J1 ≤ K := by
  intro X S hS
  change cov true true X S
  change cov false true X S at hS
  cases X <;> simp only [cov] at hS ⊢
  all_goals first | exact hS | exact all_of_id _ hS _

theorem J2_le : J2 ≤ K := by
  intro X S hS
  change cov true true X S
  change cov true false X S at hS
  cases X <;> simp only [cov] at hS ⊢
  all_goals first | exact hS | exact all_of_id _ hS _

theorem K_split {X : Ob} (S : Sieve X) (hS : S ∈ K X) : S ∈ J1 X ∨ S ∈ J2 X := by
  change cov true true X S at hS
  cases X
  · left; exact hS
  · right; exact hS
  · left; exact hS
  · left; exact hS

theorem hyp : ∀ (X : Ob) (S : Sieve X), S ∈ (J1 ⊔ J2) X → OMA.S_mo_80074.TwoStage J1 J2 S := by
  intro X S hS
  have hK : S ∈ K X := (sup_le J1_le J2_le : J1 ⊔ J2 ≤ K) X hS
  rcases K_split S hK with h1 | h2
  · refine ⟨⊤, J2.top_mem X, ?_⟩
    intro Y f _
    exact J1.pullback_stable f h1
  · refine ⟨S, h2, ?_⟩
    intro Y f hf
    rw [Sieve.pullback_eq_top_of_mem S hf]
    exact J1.top_mem Y

theorem go_sub {X Y : Ob} (hX : X ≠ .D) (k : Hm Y X) (u v : Go Y) : u = v := by
  cases k <;> first | rfl | exact absurd rfl hX | (cases X <;> first | rfl | exact absurd rfl hX)

theorem G_sheaf : Presheaf.IsSheaf J2 G := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  cases X
  · intro x hx
    exact ⟨(), fun _ k _ => go_sub (by simp) k _ _, fun _ _ => go_sub (by simp) (Hm.id Ob.A) _ _⟩
  · intro x hx
    exact ⟨(), fun _ k _ => go_sub (by simp) k _ _, fun _ _ => go_sub (by simp) (Hm.id Ob.B) _ _⟩
  · intro x hx
    exact ⟨(), fun _ k _ => go_sub (by simp) k _ _, fun _ _ => go_sub (by simp) (Hm.id Ob.C) _ _⟩
  · have hS' : S.arrows (Hm.id .D) := hS
    rw [(Sieve.id_mem_iff_eq_top).1 hS']
    exact Presieve.isSheafFor_top _

theorem F_sheaf : Presheaf.IsSheaf J1 F := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  cases X
  · have hS' : S.arrows (Hm.id .A) := hS
    rw [(Sieve.id_mem_iff_eq_top).1 hS']
    exact Presieve.isSheafFor_top _
  · have hS' : S.arrows (Hm.id .B) := hS
    rw [(Sieve.id_mem_iff_eq_top).1 hS']
    exact Presieve.isSheafFor_top _
  · have hS' : S.arrows (Hm.id .C) := hS
    rw [(Sieve.id_mem_iff_eq_top).1 hS']
    exact Presieve.isSheafFor_top _
  · have hS' : S.arrows Hm.h := hS
    intro x hx
    exfalso
    have := hx (Hm.f : Ob.B ⟶ Ob.C) (Hm.g : Ob.B ⟶ Ob.C) hS' hS' rfl
    exact Bool.false_ne_true this

theorem toA_eq {Z : Ob} (p1 p2 : Hm Z Ob.A) : p1 = p2 := by
  cases p1; cases p2; rfl

theorem P_parallel (P : Obᵒᵖ ⥤ Type) (hP : Presieve.IsSheaf J2 P) (x0 : P.obj (Opposite.op Ob.C)) :
    P.map (Quiver.Hom.op (Hm.f : Ob.B ⟶ Ob.C)) x0 = P.map (Quiver.Hom.op (Hm.g : Ob.B ⟶ Ob.C)) x0 := by
  have hmem : Sieve.generate (Presieve.singleton (Hm.a : Ob.A ⟶ Ob.B)) ∈ J2 Ob.B :=
    ⟨Ob.A, Hm.id Ob.A, Hm.a, Presieve.singleton_self _, rfl⟩
  have hsf := (Presieve.isSheafFor_iff_generate _).2 (hP _ hmem)
  rw [Presieve.isSheafFor_singleton] at hsf
  obtain ⟨y, _, huniq⟩ := hsf (P.map (Quiver.Hom.op (Hm.c : Ob.A ⟶ Ob.C)) x0) (by
    intro Z p1 p2 _
    rw [toA_eq p1 p2])
  have h1 := huniq (P.map (Quiver.Hom.op (Hm.f : Ob.B ⟶ Ob.C)) x0)
    (by beta_reduce; rw [← Functor.map_comp_apply]; rfl)
  have h2 := huniq (P.map (Quiver.Hom.op (Hm.g : Ob.B ⟶ Ob.C)) x0)
    (by beta_reduce; rw [← Functor.map_comp_apply]; rfl)
  rw [h1, h2]

end OMA.W229

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80074.main) := by
  intro hmain
  have h1 := (hmain OMA.W229.Ob OMA.W229.J1 OMA.W229.J2 OMA.W229.hyp OMA.W229.F
    OMA.W229.F_sheaf).1
  set P := OMA.W229.J2.sheafify OMA.W229.F with hPdef
  have hP2 : Presheaf.IsSheaf OMA.W229.J2 P := OMA.W229.J2.sheafify_isSheaf OMA.W229.F
  have hP2' := (isSheaf_iff_isSheaf_of_type _ _).1 hP2
  have h1' := (isSheaf_iff_isSheaf_of_type _ _).1 h1
  let ψ : P ⟶ OMA.W229.G := OMA.W229.J2.sheafifyLift OMA.W229.eta OMA.W229.G_sheaf
  have hemp : ∀ t : P.obj (Opposite.op OMA.W229.Ob.D), False := fun t =>
    Empty.elim (ψ.app (Opposite.op OMA.W229.Ob.D) t)
  let x0 : P.obj (Opposite.op OMA.W229.Ob.C) :=
    (OMA.W229.J2.toSheafify OMA.W229.F).app (Opposite.op OMA.W229.Ob.C) ()
  have hmem : Sieve.generate (Presieve.singleton
      (OMA.W229.Hm.h : OMA.W229.Ob.C ⟶ OMA.W229.Ob.D)) ∈ OMA.W229.J1 OMA.W229.Ob.D := by
    exact ⟨OMA.W229.Ob.C, OMA.W229.Hm.id OMA.W229.Ob.C, OMA.W229.Hm.h,
      Presieve.singleton_self _, rfl⟩
  have hsf := (Presieve.isSheafFor_iff_generate _).2 (h1' _ hmem)
  rw [Presieve.isSheafFor_singleton] at hsf
  obtain ⟨y, _, _⟩ := hsf x0 (by
    intro Z p1 p2 _
    have key : ∀ (Z : OMA.W229.Ob) (q1 q2 : OMA.W229.Hm Z OMA.W229.Ob.C),
        P.map (Quiver.Hom.op (q1 : Z ⟶ OMA.W229.Ob.C)) x0 = P.map (Quiver.Hom.op (q2 : Z ⟶ OMA.W229.Ob.C)) x0 := by
      intro Z q1 q2
      have hpar := OMA.W229.P_parallel P hP2' x0
      cases q1 <;> cases q2 <;> first | rfl | exact hpar | exact hpar.symm
    exact key Z p1 p2)
  exact hemp y
