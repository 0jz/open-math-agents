import OMAStatements.S_mo_224369
import Mathlib

namespace OMA.W222
open OMA.S_mo_224369

section
variable {N Q X Y : Type} [Group N] [Group Q] [MulAction N X] [MulAction Q Y]
  (φ : Q →* MulAut N)

theorem smul_rel (n : N) (x y : X) (h : (quotientRel (X := X) φ).r x y) :
    (quotientRel (X := X) φ).r (n • x) (n • y) := by
  induction h with
  | rel x y h =>
    obtain ⟨q, m, z, rfl, rfl⟩ := h
    -- n • m • z ~ φ q (n * m) • z = φ q n • φ q m • z ~ n • φ q m • z
    have h1 : generatingPair φ (n • m • z) (φ q n • φ q m • z) :=
      ⟨q, n * m, z, by rw [mul_smul], by rw [map_mul, mul_smul]⟩
    have h2 : generatingPair φ (n • φ q m • z) (φ q n • φ q m • z) :=
      ⟨q, n, φ q m • z, rfl, rfl⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h2))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

def qsmul (n : N) : Quotient (quotientRel (X := X) φ) → Quotient (quotientRel (X := X) φ) :=
  Quotient.map' (fun x => n • x) (fun x y h => smul_rel φ n x y h)

theorem qsmul_mk (n : N) (x : X) :
    qsmul φ n (Quotient.mk _ x) = Quotient.mk _ (n • x) := rfl

theorem qsmul_mul (m n : N) (a : Quotient (quotientRel (X := X) φ)) :
    qsmul φ (m * n) a = qsmul φ m (qsmul φ n a) := by
  induction a using Quotient.inductionOn with
  | h x => rw [qsmul_mk, qsmul_mk, qsmul_mk, mul_smul]

theorem qsmul_one (a : Quotient (quotientRel (X := X) φ)) : qsmul φ 1 a = a := by
  induction a using Quotient.inductionOn with
  | h x => rw [qsmul_mk, one_smul]

theorem qsmul_phi (q : Q) (n : N) (a : Quotient (quotientRel (X := X) φ)) :
    qsmul φ (φ q n) a = qsmul φ n a := by
  induction a using Quotient.inductionOn with
  | h x =>
    rw [qsmul_mk, qsmul_mk]
    apply Quotient.sound
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨q, n, x, rfl, rfl⟩)

def act (g : N ⋊[φ] Q) (p : Quotient (quotientRel (X := X) φ) × Y) :
    Quotient (quotientRel (X := X) φ) × Y :=
  (qsmul φ g.left p.1, g.right • p.2)

theorem act_mul (g h : N ⋊[φ] Q) (p : Quotient (quotientRel (X := X) φ) × Y) :
    act φ (g * h) p = act φ g (act φ h p) := by
  unfold act
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  rw [qsmul_mul, qsmul_phi, mul_smul]

theorem act_one (p : Quotient (quotientRel (X := X) φ) × Y) :
    act (Y := Y) φ 1 p = p := by
  unfold act
  simp only [SemidirectProduct.one_left, SemidirectProduct.one_right]
  rw [qsmul_one, one_smul]

def rho : (N ⋊[φ] Q) →* Equiv.Perm (Quotient (quotientRel (X := X) φ) × Y) where
  toFun g :=
    { toFun := act φ g
      invFun := act φ g⁻¹
      left_inv := fun p => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun p => by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := by
    ext p : 1
    exact act_one φ p
  map_mul' g h := by
    ext p : 1
    exact act_mul φ g h p

theorem rel_bot (h : φ = 1) : quotientRel (X := X) φ = ⊥ := by
  ext x y
  constructor
  · intro hxy
    show x = y
    induction hxy with
    | rel x y h' =>
      obtain ⟨q, m, z, rfl, rfl⟩ := h'
      rw [h]; rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hxy
    have : x = y := hxy
    rw [this]

end

theorem aux :
    ∀ (N Q X Y : Type) [Group N] [Group Q] [MulAction N X] [MulAction Q Y]
      (φ : Q →* MulAut N),
      (∃ ρ : (N ⋊[φ] Q) →* Equiv.Perm (Quotient (quotientRel (X := X) φ) × Y),
        ∀ (g : N ⋊[φ] Q) (x : X) (y : Y),
          ρ g (Quotient.mk _ x, y) = (Quotient.mk _ (g.left • x), g.right • y)) ∧
      (φ = 1 → quotientRel (X := X) φ = ⊥) := by
  intro N Q X Y _ _ _ _ φ
  exact ⟨⟨rho φ, fun g x y => rfl⟩, rel_bot φ⟩

end OMA.W222

theorem OMA.solution : type_of% @OMA.S_mo_224369.main := OMA.W222.aux
