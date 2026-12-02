import OMAStatements.S_mo_130667
import Mathlib

namespace OMA.W250

structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3

namespace Heis

open scoped commutatorElement

theorem ext' {x y : Heis} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] theorem mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : Heis) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Heis).a = 0 := rfl
@[simp] theorem one_b : (1 : Heis).b = 0 := rfl
@[simp] theorem one_c : (1 : Heis).c = 0 := rfl
@[simp] theorem inv_a (x : Heis) : (x⁻¹).a = -x.a := rfl
@[simp] theorem inv_b (x : Heis) : (x⁻¹).b = -x.b := rfl
@[simp] theorem inv_c (x : Heis) : (x⁻¹).c = -x.c + x.a * x.b := rfl

instance : Group Heis := Group.ofLeftAxioms
  (by intro x y z; refine Heis.ext' ?_ ?_ ?_ <;> simp <;> ring)
  (by intro x; refine Heis.ext' ?_ ?_ ?_ <;> simp)
  (by intro x; refine Heis.ext' ?_ ?_ ?_ <;> simp)

theorem three_zero : (3 : ZMod 3) = 0 := by decide

theorem mem_center_iff' (z : Heis) : z ∈ Subgroup.center Heis ↔ z.a = 0 ∧ z.b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have h1 := congrArg Heis.c (h ⟨1, 0, 0⟩)
    have h2 := congrArg Heis.c (h ⟨0, 1, 0⟩)
    simp at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩ g
    refine Heis.ext' ?_ ?_ ?_ <;> simp [h1, h2] <;> ring

theorem card_eq : Nat.card Heis = 3 ^ (2 * 1 + 1) := by
  have e : Heis ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
    { toFun := fun g => (g.a, g.b, g.c)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun g => rfl
      right_inv := fun t => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  norm_num

theorem card_center : Nat.card (Subgroup.center Heis) = 3 := by
  have e : Subgroup.center Heis ≃ ZMod 3 :=
    { toFun := fun z => z.1.c
      invFun := fun c => ⟨⟨0, 0, c⟩, (mem_center_iff' _).2 ⟨rfl, rfl⟩⟩
      left_inv := fun z => by
        have h := (mem_center_iff' _).1 z.2
        exact Subtype.ext (Heis.ext' h.1.symm h.2.symm rfl)
      right_inv := fun c => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

theorem comm_eq_center : commutator Heis = Subgroup.center Heis := by
  apply le_antisymm
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    refine (mem_center_iff' _).2 ⟨?_, ?_⟩
    · simp [commutatorElement_def]
    · simp [commutatorElement_def]
  · intro z hz
    have h := (mem_center_iff' _).1 hz
    have hz' : z = ⁅(⟨z.c, 0, 0⟩ : Heis), (⟨0, 1, 0⟩ : Heis)⁆ := by
      refine Heis.ext' ?_ ?_ ?_ <;> simp [commutatorElement_def, h.1, h.2]
    rw [hz', commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem comm_central (m m' z z' : Heis) (hz : z.a = 0 ∧ z.b = 0) (hz' : z'.a = 0 ∧ z'.b = 0) :
    ⁅m * z, m' * z'⁆ = ⁅m, m'⁆ := by
  refine Heis.ext' ?_ ?_ ?_ <;> simp [commutatorElement_def, hz.1, hz.2, hz'.1, hz'.2] <;> ring

def H1 : Subgroup Heis where
  carrier := {g | g.a = 0}
  mul_mem' := by intro x y hx hy; change _ = _ at *; simp [hx, hy]
  one_mem' := rfl
  inv_mem' := by intro x hx; change _ = _ at *; simp [hx]

def H2 : Subgroup Heis where
  carrier := {g | g.b = 0}
  mul_mem' := by intro x y hx hy; change _ = _ at *; simp [hx, hy]
  one_mem' := rfl
  inv_mem' := by intro x hx; change _ = _ at *; simp [hx]

theorem key3 : ∀ p q : ZMod 3, q ≠ 0 → p = 0 ∨ p + q = 0 ∨ p + -q = 0 := by decide

theorem coatom1 : IsCoatom H1 := by
  refine ⟨?_, fun K hK => ?_⟩
  · intro h
    have : (⟨1, 0, 0⟩ : Heis) ∈ H1 := h ▸ Subgroup.mem_top _
    exact absurd this (by decide : (1 : ZMod 3) ≠ 0)
  · obtain ⟨g, hgK, hgH⟩ := SetLike.exists_of_lt hK
    refine eq_top_iff.2 fun x _ => ?_
    rcases key3 x.a g.a hgH with h | h | h
    · exact hK.le h
    · have h1 : x * g ∈ K := hK.le (show (x * g).a = 0 by simpa using h)
      simpa using K.mul_mem h1 (K.inv_mem hgK)
    · have h1 : x * g⁻¹ ∈ K := hK.le (show (x * g⁻¹).a = 0 by simpa using h)
      simpa using K.mul_mem h1 hgK

theorem coatom2 : IsCoatom H2 := by
  refine ⟨?_, fun K hK => ?_⟩
  · intro h
    have : (⟨0, 1, 0⟩ : Heis) ∈ H2 := h ▸ Subgroup.mem_top _
    exact absurd this (by decide : (1 : ZMod 3) ≠ 0)
  · obtain ⟨g, hgK, hgH⟩ := SetLike.exists_of_lt hK
    refine eq_top_iff.2 fun x _ => ?_
    rcases key3 x.b g.b hgH with h | h | h
    · exact hK.le h
    · have h1 : x * g ∈ K := hK.le (show (x * g).b = 0 by simpa using h)
      simpa using K.mul_mem h1 (K.inv_mem hgK)
    · have h1 : x * g⁻¹ ∈ K := hK.le (show (x * g⁻¹).b = 0 by simpa using h)
      simpa using K.mul_mem h1 hgK

theorem frattini_eq_center : frattini Heis = Subgroup.center Heis := by
  apply le_antisymm
  · intro g hg
    have h1 : g ∈ H1 := frattini_le_coatom coatom1 hg
    have h2 : g ∈ H2 := frattini_le_coatom coatom2 hg
    exact (mem_center_iff' _).2 ⟨h1, h2⟩
  · unfold frattini Order.radical
    refine le_iInf₂ fun M hM => ?_
    have hM' : IsCoatom M := hM
    by_contra hnot
    have htop : M ⊔ Subgroup.center Heis = ⊤ :=
      hM'.2 _ (lt_of_le_of_ne le_sup_left (fun h => hnot (sup_eq_left.mp h.symm)))
    have hall : ∀ g : Heis, ∃ m ∈ M, ∃ z ∈ Subgroup.center Heis, m * z = g := by
      intro g
      have hg : g ∈ ((M ⊔ Subgroup.center Heis : Subgroup Heis) : Set Heis) := by
        rw [htop]; exact Set.mem_univ _
      rw [Subgroup.mul_normal] at hg
      exact Set.mem_mul.1 hg
    apply hnot
    rw [← comm_eq_center, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    obtain ⟨m, hm, z, hz, rfl⟩ := hall g
    obtain ⟨m', hm', z', hz', rfl⟩ := hall h
    rw [comm_central m m' z z' ((mem_center_iff' _).1 hz) ((mem_center_iff' _).1 hz'),
      commutatorElement_def]
    exact M.mul_mem (M.mul_mem (M.mul_mem hm hm') (M.inv_mem hm)) (M.inv_mem hm')

def f : Heis →* Matrix (Fin 3) (Fin 3) (ZMod 3) where
  toFun g := !![1, g.a, g.c; 0, 1, g.b; 0, 0, 1]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' := by
    intro x y
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

def rho : Heis →* Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) := f.toHomUnits

theorem rho_inj : Function.Injective rho := by
  intro x y h
  have h' : f x = f y := congrArg Units.val h
  have h01 := congrFun (congrFun h' 0) 1
  have h02 := congrFun (congrFun h' 0) 2
  have h12 := congrFun (congrFun h' 1) 2
  simp [f] at h01 h02 h12
  exact Heis.ext' h01 h12 h02

def e : Heis ≃* Heis where
  toFun g := ⟨g.a, g.a + g.b, g.c + 2 * g.a * g.a⟩
  invFun g := ⟨g.a, g.b - g.a, g.c - 2 * g.a * g.a⟩
  left_inv g := by refine Heis.ext' ?_ ?_ ?_ <;> simp
  right_inv g := by refine Heis.ext' ?_ ?_ ?_ <;> simp
  map_mul' x y := by
    refine Heis.ext' ?_ ?_ ?_
    · simp
    · simp; ring
    · simp
      linear_combination x.a * y.a * three_zero

theorem fixes : OMA.S_mo_130667.FixesCenter e := by
  intro z hz
  have h := (mem_center_iff' _).1 hz
  show (⟨z.a, z.a + z.b, z.c + 2 * z.a * z.a⟩ : Heis) = z
  refine Heis.ext' ?_ ?_ ?_ <;> simp [h.1]

theorem conj_quad {R : Type} [Ring R] (U V Y : R) (hUV : U * V = 1) (hVU : V * U = 1)
    (h : Y * Y + 1 = Y + Y) : (U * Y * V) * (U * Y * V) + 1 = U * Y * V + U * Y * V := by
  have h1 : (U * Y * V) * (U * Y * V) = U * (Y * Y) * V := by
    calc (U * Y * V) * (U * Y * V) = U * Y * (V * U) * Y * V := by simp only [mul_assoc]
      _ = U * (Y * Y) * V := by rw [hVU]; simp only [mul_assoc, mul_one]
  have h2 : U * (Y * Y + 1) * V = U * (Y + Y) * V := by rw [h]
  simp only [mul_add, add_mul, mul_one] at h2
  rw [h1, ← hUV]
  exact h2

theorem not_induced : ¬ OMA.S_mo_130667.InducedBySL rho e := by
  rintro ⟨s, hs⟩
  have h := congrArg Units.val (hs ⟨1, 0, 0⟩)
  rw [Units.val_mul, Units.val_mul] at h
  have hY : f ⟨1, 0, 0⟩ * f ⟨1, 0, 0⟩ + 1 = f ⟨1, 0, 0⟩ + f ⟨1, 0, 0⟩ := by decide
  have hX : ¬ (f ⟨1, 1, 2⟩ * f ⟨1, 1, 2⟩ + 1 = f ⟨1, 1, 2⟩ + f ⟨1, 1, 2⟩) := by decide
  have hq := conj_quad (Matrix.SpecialLinearGroup.toGL s).val
    ((Matrix.SpecialLinearGroup.toGL s)⁻¹).val (f ⟨1, 0, 0⟩)
    (Units.mul_inv _) (Units.inv_mul _) hY
  apply hX
  have h' : f ⟨1, 1, 2⟩ = (Matrix.SpecialLinearGroup.toGL s).val * f ⟨1, 0, 0⟩ *
      ((Matrix.SpecialLinearGroup.toGL s)⁻¹).val := h
  rw [h']
  exact hq

end Heis
end OMA.W250

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130667.main) := by
  intro h
  have h1 := (h OMA.W250.Heis 3 1 Nat.prime_three ⟨1, rfl⟩ OMA.W250.Heis.card_eq
    ⟨OMA.W250.Heis.card_center, OMA.W250.Heis.comm_eq_center, OMA.W250.Heis.frattini_eq_center⟩
    (ZMod 3) (Fin 3) OMA.W250.Heis.rho OMA.W250.Heis.rho_inj).1 OMA.W250.Heis.e
    OMA.W250.Heis.fixes
  exact OMA.W250.Heis.not_induced h1
