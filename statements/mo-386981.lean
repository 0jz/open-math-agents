import Mathlib

/-! Birkhoff's HSP theorem in categories other than Set
https://mathoverflow.net/questions/386981

A local SPH criterion on generalized elements. Each finite tuple of arrows into
a candidate algebra must lift through a homomorphic image of a subalgebra of a
product of generalized-element algebras of members of the class.
-/
namespace OMA.S_mo_386981
open CategoryTheory CategoryTheory.Limits
universe u v w
noncomputable section
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] (L : ℕ → Type w)
structure Alg where
  obj : C
  op : ∀ {k}, L k → ((Limits.piObj (fun _ : Fin k => obj)) ⟶ obj)
inductive Term (n : ℕ) where
  | var : Fin n → Term n
  | app {k} : L k → (Fin k → Term n) → Term n
variable {L}
def act (A : Alg (C := C) L) {X : C} {k} (f : L k) (t : Fin k → (X ⟶ A.obj)) : X ⟶ A.obj := Pi.lift t ≫ A.op f

def evalT (A : Alg (C := C) L) {X : C} {n} (x : Fin n → (X ⟶ A.obj)) : Term L n → (X ⟶ A.obj)
  | .var i => x i
  | .app f a => act A f (fun i => evalT A x (a i))

abbrev Law (L : ℕ → Type w) := (n : ℕ) × (Term L n × Term L n)
def Holds (A : Alg (C := C) L) (e : Law L) := ∀ (X : C) (x : Fin e.1 → (X ⟶ A.obj)), evalT A x e.2.1 = evalT A x e.2.2

def LocalCover (K : Set (Alg (C := C) L)) (A : Alg (C := C) L) :=
  ∀ (X : C) (n : ℕ) (x : Fin n → (X ⟶ A.obj)),
    ∃ (I : Type (max u v w)) (B : I → Alg (C := C) L) (_ : ∀ i, B i ∈ K) (Y : I → C)
      (D : Set (∀ i, Y i ⟶ (B i).obj))
      (cl : ∀ {k} (f : L k) (a : Fin k → D), (fun i => act (B i) f (fun j => (a j).1 i)) ∈ D)
      (h : D → (X ⟶ A.obj)),
      (∀ {k} (f : L k) (a : Fin k → D), h ⟨_, cl f a⟩ = act A f (fun j => h (a j))) ∧
      ∀ j, x j ∈ Set.range h

theorem main : ∀ (C : Type u) [Category.{v} C] [HasFiniteProducts C] (L : ℕ → Type w) (K : Set (Alg (C := C) L)),
    (∃ S : Set (Law L), ∀ A, A ∈ K ↔ ∀ e ∈ S, Holds A e) ↔
    ∀ A, LocalCover K A → A ∈ K := by sorry
end
end OMA.S_mo_386981
