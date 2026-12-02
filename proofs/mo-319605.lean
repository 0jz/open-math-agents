import OMAStatements.S_mo_319605
import Mathlib
open OMA.S_mo_319605
private lemma lead {A : Type*} [CommRing A] (a b c d : A) (hd : ∀ x, F a b c d x = 0 → IsUnit (D a b c x)) :
    (∀ y, F 1 b (a*c) (a^2*d) y = 0 → IsUnit a → IsUnit (D 1 b (a*c) y)) ∧
    (∃ E : {x : A // F a b c d x = 0 ∧ IsUnit a} ≃ {y : A // F 1 b (a*c) (a^2*d) y = 0 ∧ IsUnit a}, ∀ x, (E x).val = a*x.val) := by
  classical
  have eqn (x : A) : F 1 b (a*c) (a^2*d) (a*x) = a^2*F a b c d x := by unfold F; ring
  have back (y : A) (h : IsUnit a) : a*(↑(h.unit⁻¹)*y) = y := by
    calc
      _ = (↑h.unit : A)*(↑(h.unit⁻¹)*y) := congrArg (fun z : A => z*(↑(h.unit⁻¹)*y)) h.unit_spec.symm
      _ = _ := by simp [← mul_assoc]
  have root (y : A) (hy : F 1 b (a*c) (a^2*d) y = 0) (h : IsUnit a) : F a b c d (↑(h.unit⁻¹)*y) = 0 := by
    apply (h.pow 2).mul_left_cancel
    rw [mul_zero, ← eqn, back, hy]
  constructor
  · intro y hy h
    let x := (↑(h.unit⁻¹) : A)*y
    have he : D 1 b (a*c) y = a*D a b c x := by rw [← back y h]; change D 1 b (a*c) (a*x) = a*D a b c x; unfold D; ring
    exact he ▸ h.mul (hd x (root y hy h))
  · refine ⟨{toFun := fun x => ⟨a*x.val, by rw [eqn, x.property.1, mul_zero], x.property.2⟩, invFun := fun y => ⟨_, root _ y.property.1 y.property.2, y.property.2⟩, left_inv := ?_, right_inv := ?_}, fun _ => rfl⟩
    · intro x; apply Subtype.ext; apply x.property.2.mul_left_cancel; exact back _ _
    · intro y; apply Subtype.ext; exact back _ _

theorem OMA.solution : type_of% @OMA.S_mo_319605.main := by
  intro R _ a b c d ha H A _ q
  dsimp only
  generalize hl : q a = l; generalize hm : q b = m; generalize hn : q c = n; generalize he : q d = e
  have hd : ∀ x, F l m n e x = 0 → IsUnit (D l m n x) := by subst l m n e; exact H A q
  obtain ⟨h1,h2⟩ := lead l m n e hd
  refine ⟨?_,h1,h2,?_⟩
  · intro x hx
    let I := Ideal.span ({l, G l m n 0 x, G l m n 1 x} : Set A)
    have hL : l ∈ I := Ideal.subset_span (by simp)
    have h0 : G l m n 0 x ∈ I := Ideal.subset_span (by simp)
    have hO : G l m n 1 x ∈ I := Ideal.subset_span (by simp)
    have eqn : D l m n x = (1-x)*G l m n 0 x+x*G l m n 1 x+(x^2-x)*l := by unfold G D; ring
    exact I.eq_top_of_isUnit_mem (by rw [eqn]; exact I.add_mem (I.add_mem (I.mul_mem_left _ h0) (I.mul_mem_left _ hO)) (I.mul_mem_left _ hL)) (hd x hx)
  · intro t
    let B := 3*l*t+m; let C := D l m n t; let T := F l m n e t
    let P := F 1 (-C) (B*T) (-l*T^2)
    have rel (x : A) : F l m n e x = (x-t)*G l m n t x+T := by unfold G T F D; ring
    have ident (x : A) : P (G l m n t x) =
        F l m n e x * (G l m n t x * (l * (x - t) + B) - l * T) := by
      simp only [P, T, B, C, F, G, D]; ring
    have fw (x : A) (hx : F l m n e x = 0) : P (G l m n t x) = 0 := by
      rw [ident, hx, zero_mul]
    let inv := fun (y : A) (h : IsUnit y) => t-T*↑(h.unit⁻¹)
    have hi (y : A) (h : IsUnit y) : (inv y h-t)*y = -T := by
      dsimp [inv]
      rw [sub_sub_cancel_left]
      calc
        _ = -(T * ↑(h.unit⁻¹)) * (↑h.unit : A) := congrArg (fun z : A => -(T * ↑(h.unit⁻¹)) * z) h.unit_spec.symm
        _ = _ := by simp [mul_assoc]
    have hg (y : A) (hy : P y = 0) (h : IsUnit y) : G l m n t (inv y h) = y := by
      apply (h.pow 2).mul_right_cancel
      have i := hi y h
      unfold P F at hy
      unfold G
      linear_combination (l*((inv y h-t)*y-T)+B*y)*i - hy
    have hr (y : A) (hy : P y = 0) (h : IsUnit y) : F l m n e (inv y h) = 0 := by rw [rel,hg y hy h,hi]; ring
    constructor
    · intro y hy h
      have i := hi y h; have j := hg y hy h
      have heq : D 1 (-C) (B*T) y = y*D l m n (inv y h) := by
        unfold G D B C at *
        simp only [D] at *
        linear_combination -3*y*j + (3*l*t+m)*i
      exact heq ▸ h.mul (hd _ (hr y hy h))
    · refine ⟨{toFun := fun x => ⟨_, fw _ x.property.1,x.property.2⟩, invFun := fun y => ⟨_,hr _ y.property.1 y.property.2, by rw [hg _ y.property.1 y.property.2]; exact y.property.2⟩, left_inv := ?_,right_inv := ?_}, fun _ => rfl⟩
      · intro x; apply Subtype.ext; apply x.property.2.mul_right_cancel
        have i := hi _ x.property.2; have r := rel x.val; rw [x.property.1] at r
        linear_combination i + r
      · intro y; apply Subtype.ext; exact hg _ y.property.1 y.property.2
