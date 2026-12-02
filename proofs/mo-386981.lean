import OMAStatements.S_mo_386981
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_386981

theorem OMA.solution : type_of% @OMA.S_mo_386981.main := by
  classical
  intro C _ _ L K
  constructor
  · rintro ⟨S, hS⟩ A hc
    apply (hS A).2
    intro e he X x
    obtain ⟨I,B,hB,Y,D,cl,h,hh,hl⟩ := hc X e.1 x
    choose z hz using hl
    have liftable (t : Term L e.1) : ∃ d : D, (∀ i, d.1 i = evalT (B i) (fun j => (z j).1 i) t) ∧ h d = evalT A x t := by
      induction t with
      | var j => exact ⟨z j, fun _ => rfl, hz j⟩
      | app f a ih =>
        choose ds hd hv using ih
        refine ⟨⟨_, cl f ds⟩, ?_, (hh f ds).trans (congrArg (act A f) (funext hv))⟩
        intro i
        exact congrArg (act (B i) f) (funext fun j => hd j i)
    obtain ⟨s, hs, h1⟩ := liftable e.2.1
    obtain ⟨t, ht, h2⟩ := liftable e.2.2
    rw [← h1, ← h2]
    apply congrArg h
    apply Subtype.ext
    funext i
    rw [hs, ht]
    exact (hS _).1 (hB i) e he _ _
  · intro close
    refine ⟨{e | ∀ B ∈ K, Holds B e}, fun A => ⟨fun ha e h => h A ha, ?_⟩⟩
    intro ha
    apply close
    intro X n x
    let I := (B : {b // b ∈ K}) × (Y : C) × (Fin n → (Y ⟶ B.1.obj))
    let g (t : Term L n) (i : I) := evalT i.1.1 i.2.2 t
    have compat (s t : Term L n) (h : g s = g t) : evalT A x s = evalT A x t := by
      apply ha ⟨n,s,t⟩ _ X x
      intro B hb Y y
      exact congrFun h ⟨⟨B,hb⟩,Y,y⟩
    let D := Set.range g
    let r (d : D) := Classical.choose d.2
    have hr (d : D) : g (r d) = d.1 := Classical.choose_spec d.2
    have cl {k} (f : L k) (a : Fin k → D) : (fun i : I => act i.1.1 f (fun j => (a j).1 i)) ∈ D := by
      refine ⟨Term.app f (fun j => r (a j)), ?_⟩
      funext i
      apply congrArg (act i.1.1 f)
      exact funext fun j => congrFun (hr (a j)) i
    refine ⟨I, fun i => i.1.1, fun i => i.1.2, fun i => i.2.1, D, @cl, fun d => evalT A x (r d), ?_, ?_⟩
    · intro k f a
      apply compat _ (.app f (fun j => r (a j)))
      refine (hr _).trans ?_
      funext i
      apply congrArg (act i.1.1 f)
      exact funext fun j => (congrFun (hr (a j)) i).symm
    · intro j
      refine ⟨⟨g (.var j), ⟨_,rfl⟩⟩, ?_⟩
      exact compat _ (.var j) (hr _)
