import Mathlib
/-! # Explicit standard étale charts for a cubic
https://mathoverflow.net/questions/319605

The presentations are expressed on points in every commutative test algebra:
a localized monogenic presentation has points given by roots where the
denominator is a unit. The charts are the leading-coefficient chart and the
two divided-difference charts based at 0 and 1. -/
namespace OMA.S_mo_319605
universe u
variable {R : Type*} [CommRing R]
def F (a b c d x : R) := ((a*x+b)*x+c)*x+d
def D (a b c x : R) := (3*a*x+2*b)*x+c
def G (a b c t x : R) := (a*(x-t)+(3*a*t+b))*(x-t)+D a b c t

theorem main : ∀ (R : Type*) [CommRing R] (a b c d : R), a ≠ 0 →
    (∀ (A : Type u) [CommRing A] (q : R →+* A) (x : A),
      F (q a) (q b) (q c) (q d) x = 0 → IsUnit (D (q a) (q b) (q c) x)) →
    ∀ (A : Type u) [CommRing A] (q : R →+* A),
    let l := q a; let m := q b; let n := q c; let e := q d
    (∀ x, F l m n e x = 0 → Ideal.span ({l, G l m n 0 x, G l m n 1 x} : Set A) = ⊤) ∧
    (∀ y, F 1 m (l*n) (l^2*e) y = 0 → IsUnit l → IsUnit (D 1 m (l*n) y)) ∧
    (∃ E : {x : A // F l m n e x = 0 ∧ IsUnit l} ≃
      {y : A // F 1 m (l*n) (l^2*e) y = 0 ∧ IsUnit l}, ∀ x, (E x).val = l*x.val) ∧
    ∀ t : A, let B := 3*l*t+m; let C := D l m n t; let T := F l m n e t
      (∀ y, F 1 (-C) (B*T) (-l*T^2) y = 0 → IsUnit y → IsUnit (D 1 (-C) (B*T) y)) ∧
      ∃ E : {x : A // F l m n e x = 0 ∧ IsUnit (G l m n t x)} ≃
        {y : A // F 1 (-C) (B*T) (-l*T^2) y = 0 ∧ IsUnit y}, ∀ x, (E x).val = G l m n t x.val := by sorry
end OMA.S_mo_319605
