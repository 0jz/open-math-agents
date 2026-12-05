import OMAStatements.S_mo_251385
import Mathlib

open OMA.S_mo_251385

universe u v

theorem aux251385_ext_coe {A : Type u} {B : Type v} [DistribLattice A] [Order.Coframe B]
    (f : SupHom A B) (a : A) : extend f (a : WithBot A) = f a := rfl

theorem aux251385_ext_bot {A : Type u} {B : Type v} [DistribLattice A] [Order.Coframe B]
    (f : SupHom A B) : extend f (⊥ : WithBot A) = ⊥ := rfl

theorem aux251385_ext_le {A : Type u} {B : Type v} [DistribLattice A] [Order.Coframe B]
    {h f : SupHom A B} (hf : h ≤ f) (x : WithBot A) : extend h x ≤ extend f x := by
  induction x using WithBot.recBotCoe with
  | bot => exact le_refl _
  | coe a => exact hf a

theorem aux251385_ext_sup {A : Type u} {B : Type v} [DistribLattice A] [Order.Coframe B]
    (h f : SupHom A B) (x : WithBot A) : extend (h ⊔ f) x = extend h x ⊔ extend f x := by
  induction x using WithBot.recBotCoe with
  | bot => exact (bot_sup_eq (⊥ : B)).symm
  | coe a => rfl

theorem aux251385_split {A : Type u} {B : Type v} [DistribLattice A] [Order.Coframe B]
    (h : SupHom A B) (a : A) (p : Decomposition a) :
    h a = extend h p.val.1 ⊔ extend h p.val.2 := by
  have e : extend h (p.val.1 ⊔ p.val.2) = extend h p.val.1 ⊔ extend h p.val.2 :=
    map_sup _ _ _
  rw [p.property] at e
  exact e

theorem aux251385_mono {A : Type u} {B : Type v} [DistribLattice A] [Order.Coframe B]
    (f g : SupHom A B) {a c : A} (hac : a ≤ c) : meetValue f g a ≤ meetValue f g c := by
  unfold meetValue
  refine le_iInf fun p => ?_
  have hp : (p.val.1 ⊓ (a : WithBot A)) ⊔ (p.val.2 ⊓ (a : WithBot A)) = (a : WithBot A) := by
    rw [← inf_sup_right, p.property]
    exact inf_eq_right.2 (WithBot.coe_le_coe.2 hac)
  refine iInf_le_of_le ⟨(p.val.1 ⊓ (a : WithBot A), p.val.2 ⊓ (a : WithBot A)), hp⟩ ?_
  exact sup_le_sup (OrderHomClass.mono (extend f) inf_le_left)
    (OrderHomClass.mono (extend g) inf_le_left)

theorem aux251385_map_sup {A : Type u} {B : Type v} [DistribLattice A] [Order.Coframe B]
    (f g : SupHom A B) (a b : A) :
    meetValue f g (a ⊔ b) = meetValue f g a ⊔ meetValue f g b := by
  apply le_antisymm
  · unfold meetValue
    rw [iInf_sup_iInf]
    refine le_iInf fun pq => ?_
    have hp : (pq.1.val.1 ⊔ pq.2.val.1) ⊔ (pq.1.val.2 ⊔ pq.2.val.2) =
        ((a ⊔ b : A) : WithBot A) := by
      rw [sup_sup_sup_comm, pq.1.property, pq.2.property, WithBot.coe_sup]
    refine iInf_le_of_le ⟨(pq.1.val.1 ⊔ pq.2.val.1, pq.1.val.2 ⊔ pq.2.val.2), hp⟩ ?_
    show extend f (pq.1.val.1 ⊔ pq.2.val.1) ⊔ extend g (pq.1.val.2 ⊔ pq.2.val.2) ≤ _
    rw [map_sup, map_sup, sup_sup_sup_comm]
  · exact sup_le (aux251385_mono f g le_sup_left) (aux251385_mono f g le_sup_right)

theorem OMA.solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  refine ⟨fun f g => ⟨meetValue f g, aux251385_map_sup f g⟩, fun f g a => rfl, ?_, ?_⟩
  · intro f g
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show ∀ a : A, meetValue f g a ≤ f a
      intro a
      unfold meetValue
      refine iInf_le_of_le ⟨((a : WithBot A), ⊥), sup_bot_eq _⟩ ?_
      show extend f (a : WithBot A) ⊔ extend g ⊥ ≤ f a
      rw [aux251385_ext_coe, aux251385_ext_bot, sup_bot_eq]
    · show ∀ a : A, meetValue f g a ≤ g a
      intro a
      unfold meetValue
      refine iInf_le_of_le ⟨(⊥, (a : WithBot A)), bot_sup_eq _⟩ ?_
      show extend f ⊥ ⊔ extend g (a : WithBot A) ≤ g a
      rw [aux251385_ext_coe, aux251385_ext_bot, bot_sup_eq]
    · intro h hh
      show ∀ a : A, h a ≤ meetValue f g a
      intro a
      unfold meetValue
      refine le_iInf fun p => ?_
      rw [aux251385_split h a p]
      exact sup_le_sup (aux251385_ext_le hh.1 _) (aux251385_ext_le hh.2 _)
  · intro f g h
    apply DFunLike.ext
    intro a
    show h a ⊔ meetValue f g a = meetValue (h ⊔ f) (h ⊔ g) a
    unfold meetValue
    rw [sup_iInf_eq]
    refine iInf_congr fun p => ?_
    rw [aux251385_ext_sup, aux251385_ext_sup, aux251385_split h a p, sup_sup_sup_comm]
