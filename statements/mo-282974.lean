import Mathlib

/-!
# Semigroup cohomology of the semigroup of Hilbert polynomials

Source: https://mathoverflow.net/questions/282974
Credit: @bufoproover

Let G be the multiplicative semigroup in ℚ[x] of Hilbert polynomials of
closed subschemes of projective spaces ℙᴺ, with N ranging over all natural
numbers. The zero polynomial is excluded: Mingchen Xia explicitly made
this convention in the comments on the source question on October 8, 2017.
The constant polynomial 1 is the identity. Macaulay's theorem
characterizes the possible polynomials.

The possible Hilbert polynomials are independent of the ground field, so
we use ℚ. A nonzero polynomial belongs to G if, for some N and some
homogeneous ideal in the polynomial ring in N + 1 variables of degree
one, its value at n equals the dimension of the degree-n part of the
quotient for every natural number n from some threshold onward. No
saturation condition is needed for these eventual values.

With ℤ/2ℤ as a trivial G-module, calculate H²(G, ℤ/2ℤ) explicitly.
Here ordinary semigroup cohomology in degree two is represented by
normalized bar 2-cocycles modulo coboundaries of normalized 1-cochains.
Normalization means that a cochain vanishes whenever any argument is 1.
Products in the bar formulas are expressed by equalities in ℚ[x].

The asserted calculation is an isomorphism of additive groups with the
full product of copies of ℤ/2ℤ indexed by ℕ, not the direct sum.
-/

namespace OMA.S_mo_282974

noncomputable def hilbertFunction {N : ℕ}
    (I : Ideal (MvPolynomial (Fin (N + 1)) ℚ)) (n : ℕ) : ℕ :=
  Module.finrank ℚ
    ↥(Submodule.map (Submodule.mkQ (Submodule.restrictScalars ℚ I))
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℚ n))

def IsNonzeroHilbertPolynomial (p : Polynomial ℚ) : Prop :=
  p ≠ 0 ∧
    ∃ (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) ℚ)),
      (by
        letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℚ) := by
          apply MvPolynomial.gradedAlgebra
        exact Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℚ) I) ∧
        ∃ m : ℕ, ∀ n : ℕ, m ≤ n → p.eval (n : ℚ) = (hilbertFunction I n : ℚ)

abbrev G := {p : Polynomial ℚ // IsNonzeroHilbertPolynomial p}

def cocycles : AddSubgroup (G → G → ZMod 2) where
  carrier := {f |
    (∀ x y : G, (x.val = 1 ∨ y.val = 1) → f x y = 0) ∧
      ∀ x y z u v : G, u.val = x.val * y.val → v.val = y.val * z.val →
        f x y + f u z = f y z + f x v}
  zero_mem' := by
    constructor <;> intros <;> rfl
  add_mem' := by
    intro f g hf hg
    obtain ⟨hf₀, hf₂⟩ := hf
    obtain ⟨hg₀, hg₂⟩ := hg
    constructor
    · intro x y h
      change f x y + g x y = 0
      simp only [hf₀ x y h, hg₀ x y h, add_zero]
    · intro x y z u v hu hv
      change (f x y + g x y) + (f u z + g u z) =
        (f y z + g y z) + (f x v + g x v)
      calc
        _ = (f x y + f u z) + (g x y + g u z) := by abel
        _ = (f y z + f x v) + (g y z + g x v) := by
          rw [hf₂ x y z u v hu hv, hg₂ x y z u v hu hv]
        _ = _ := by abel
  neg_mem' := by
    intro f hf
    obtain ⟨hf₀, hf₂⟩ := hf
    constructor
    · intro x y h
      change -(f x y) = 0
      simp only [hf₀ x y h, neg_zero]
    · intro x y z u v hu hv
      change -(f x y) + -(f u z) = -(f y z) + -(f x v)
      simpa only [neg_add] using
        congrArg (fun a : ZMod 2 => -a) (hf₂ x y z u v hu hv)

def coboundaries : AddSubgroup ↥cocycles where
  carrier := {f |
    ∃ b : G → ZMod 2, (∀ x : G, x.val = 1 → b x = 0) ∧
      ∀ x y u : G, u.val = x.val * y.val → f.val x y = b x + b y - b u}
  zero_mem' := by
    refine ⟨0, ?_, ?_⟩
    · intro x hx
      rfl
    · intro x y u hu
      change (0 : ZMod 2) = 0 + 0 - 0
      simp
  add_mem' := by
    intro f g hf hg
    obtain ⟨b, hb₀, hb₂⟩ := hf
    obtain ⟨c, hc₀, hc₂⟩ := hg
    refine ⟨b + c, ?_, ?_⟩
    · intro x hx
      change b x + c x = 0
      simp only [hb₀ x hx, hc₀ x hx, add_zero]
    · intro x y u hu
      change f.val x y + g.val x y =
        (b x + c x) + (b y + c y) - (b u + c u)
      rw [hb₂ x y u hu, hc₂ x y u hu]
      abel
  neg_mem' := by
    intro f hf
    obtain ⟨b, hb₀, hb₂⟩ := hf
    refine ⟨-b, ?_, ?_⟩
    · intro x hx
      change -(b x) = 0
      simp only [hb₀ x hx, neg_zero]
    · intro x y u hu
      change -(f.val x y) = -(b x) + -(b y) - (-(b u))
      rw [hb₂ x y u hu]
      abel

theorem main : Nonempty ((↥cocycles ⧸ coboundaries) ≃+ (ℕ → ZMod 2)) := by
  sorry

end OMA.S_mo_282974
