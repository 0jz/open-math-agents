import OMAStatements.S_mo_441514
import Mathlib

namespace OMA.W259Q

open OMA.S_mo_441514

def P2 : Signature := ⟨Bool, fun _ => Unit⟩

def M2 : PolyMonad P2 where
  pure := fun x => ⟨false, fun _ => x⟩
  bind := fun a f => ⟨xor a.1 (f (a.2 ())).1, (f (a.2 ())).2⟩
  pure_bind := by
    intro X Y x f
    rcases h : f x with ⟨b, g⟩
    cases b <;> rfl
  bind_pure := by
    intro X a
    rcases a with ⟨b, g⟩
    cases b <;> rfl
  bind_assoc := by
    intro X Y Z a f g
    rcases a with ⟨b, h⟩
    change (⟨xor (xor b (f (h ())).1) (g ((f (h ())).2 ())).1, (g ((f (h ())).2 ())).2⟩ : P2.Obj Z)
      = ⟨xor b (xor (f (h ())).1 (g ((f (h ())).2 ())).1), (g ((f (h ())).2 ())).2⟩
    generalize f (h ()) = p
    rcases p with ⟨c, k⟩
    generalize g (k ()) = q
    rcases q with ⟨d, m⟩
    cases b <;> cases c <;> cases d <;> rfl
  bind_map := by
    intro X Y a f
    rcases a with ⟨b, h⟩
    cases b <;> rfl

theorem not_free : ¬ IsFree M2 := by
  rintro ⟨Q, e, h1, h2⟩
  have hb := h2 Unit Unit (⟨true, fun _ => ()⟩ : P2.Obj Unit) (fun _ => (⟨true, fun _ => ()⟩ : P2.Obj Unit))
  have hp : M2.bind (⟨true, fun _ => ()⟩ : P2.Obj Unit) (fun _ => (⟨true, fun _ => ()⟩ : P2.Obj Unit))
      = M2.pure () := rfl
  rw [hp, h1] at hb
  rcases ht : e Unit (⟨true, fun _ => ()⟩ : P2.Obj Unit) with x | ⟨s, args⟩
  · have h3 : e Unit (⟨true, fun _ => ()⟩ : P2.Obj Unit) = e Unit (M2.pure ()) := by
      rw [ht, h1]
    have h4 := (e Unit).injective h3
    have h5 := congrArg Sigma.fst h4
    exact Bool.noConfusion h5
  · rw [ht] at hb
    simp [Term.subst] at hb

theorem has_quine : HasQuine M2 := by
  refine ⟨fun X v => cond v.1 (Term.node true fun i => Term.leaf (v.2 i)) (Term.leaf (v.2 ())),
    ?_, ?_, ?_⟩
  · intro X Y f v
    rcases v with ⟨b, g⟩
    cases b <;> rfl
  · intro X v
    rcases v with ⟨b, g⟩
    cases b <;> rfl
  · refine ⟨Unit, ⟨false, fun _ => ()⟩, ?_⟩
    simp [Term.lift]

end OMA.W259Q

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) := by
  intro h
  exact OMA.W259Q.not_free (h _ _ OMA.W259Q.has_quine)
