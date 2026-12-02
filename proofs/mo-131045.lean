import OMAStatements.S_mo_131045

namespace OMA.UT

open scoped commutatorElement

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev K := GaloisField 2 2

structure U (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

theorem extU {R : Type} {x y : U R} (a : x.a = y.a) (b : x.b = y.b) (c : x.c = y.c)
    (d : x.d = y.d) (e : x.e = y.e) (f : x.f = y.f) : x = y := by
  cases x; cases y; congr

section
variable {R : Type} [CommRing R]

def mul (x y : U R) : U R :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d+x.a*y.b,
    x.e+y.e+x.b*y.c, x.f+y.f+x.a*y.e+x.d*y.c⟩

def inv (x : U R) : U R :=
  ⟨-x.a, -x.b, -x.c, -x.d+x.a*x.b, -x.e+x.b*x.c,
    -x.f+x.a*x.e+x.d*x.c-x.a*x.b*x.c⟩

def one : U R := ⟨0,0,0,0,0,0⟩

instance : Group (U R) where
  mul := mul
  one := one
  inv := inv
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    apply extU <;> dsimp [mul] <;> ring
  one_mul x := by
    change mul one x = x
    apply extU <;> dsimp [mul, one] <;> ring
  mul_one x := by
    change mul x one = x
    apply extU <;> dsimp [mul, one] <;> ring
  inv_mul_cancel x := by
    change mul (inv x) x = one
    apply extU <;> dsimp [mul, inv, one] <;> ring

theorem mul_unfold (x y : U R) : x * y = mul x y := rfl
theorem inv_unfold (x : U R) : x⁻¹ = inv x := rfl

def lin (r s t : R) : U R →* Multiplicative R where
  toFun x := Multiplicative.ofAdd (r*x.a+s*x.b+t*x.c)
  map_one' := by change r*0+s*0+t*0 = (0 : R); ring
  map_mul' x y := by
    change r*(x.a+y.a)+s*(x.b+y.b)+t*(x.c+y.c) =
      (r*x.a+s*x.b+t*x.c)+(r*y.a+s*y.b+t*y.c)
    ring

end

def tuple {R : Type} : U R ≃ (R × R × R × R × R × R) where
  toFun x := (x.a,x.b,x.c,x.d,x.e,x.f)
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩
  left_inv := by rintro ⟨_,_,_,_,_,_⟩; rfl
  right_inv := by rintro ⟨_,_,_,_,_,_⟩; rfl

instance : Finite (U K) := Finite.of_injective tuple tuple.injective

theorem cardK : Nat.card K = 4 := by rw [GaloisField.card] <;> decide

theorem pU : IsPGroup 2 (U K) := by
  apply IsPGroup.of_card (n := 12)
  rw [Nat.card_congr tuple]
  simp [Nat.card_prod, cardK]

theorem lin_surj {r s t : K} (h : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) :
    Function.Surjective (lin r s t) := by
  intro y
  rcases h with hr | hs | ht
  · refine ⟨⟨r⁻¹*y.toAdd,0,0,0,0,0⟩, ?_⟩
    change r*(r⁻¹*y.toAdd)+s*0+t*0 = y.toAdd
    simp [hr]
  · refine ⟨⟨0,s⁻¹*y.toAdd,0,0,0,0⟩, ?_⟩
    change r*0+s*(s⁻¹*y.toAdd)+t*0 = y.toAdd
    simp [hs]
  · refine ⟨⟨0,0,t⁻¹*y.toAdd,0,0,0⟩, ?_⟩
    change r*0+s*0+t*(t⁻¹*y.toAdd) = y.toAdd
    simp [ht]

theorem lin_zero {M : Subgroup (U K)} (hm : M.index < 4) {r s t : K}
    (h : ∀ y ∈ M, r*y.a+s*y.b+t*y.c = 0) : r = 0 ∧ s = 0 ∧ t = 0 := by
  classical
  by_contra hn
  have hh : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 := by tauto
  have hle : M ≤ (lin r s t).ker := fun y hy => h y hy
  have hd := Subgroup.index_dvd_of_le hle
  have he := QuotientGroup.quotientKerEquivOfSurjective (lin r s t) (lin_surj hh)
  have hi : (lin r s t).ker.index = 4 := (Nat.card_congr he.toEquiv).trans cardK
  rw [hi] at hd
  exact (Nat.not_le_of_gt hm) (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hd)

theorem small_central {M : Subgroup (U K)} (hm : M.index < 4) {x : U K}
    (hx : ∀ y ∈ M, y * x = x * y) : x = ⟨0,0,0,0,0,x.f⟩ := by
  have h₁ := lin_zero hm (r := -x.b) (s := x.a) (t := 0) (by
    intro y hy
    have h := congrArg U.d (hx y hy)
    change y.d+x.d+y.a*x.b = x.d+y.d+x.a*y.b at h
    linear_combination -h)
  have h₂ := lin_zero hm (r := 0) (s := -x.c) (t := x.b) (by
    intro y hy
    have h := congrArg U.e (hx y hy)
    change y.e+x.e+y.b*x.c = x.e+y.e+x.b*y.c at h
    linear_combination -h)
  have ha := h₁.2.1
  have hc := neg_eq_zero.mp h₂.2.1
  have h₃ := lin_zero hm (r := -x.e) (s := 0) (t := x.d) (by
    intro y hy
    have h := congrArg U.f (hx y hy)
    change y.f+x.f+y.a*x.e+y.d*x.c = x.f+y.f+x.a*y.e+x.d*y.c at h
    rw [ha, hc] at h
    linear_combination -h)
  exact extU ha h₂.2.2 hc h₃.2.2 (neg_eq_zero.mp h₃.1) rfl

theorem F_comm (z : K) (y : U K) : y * (⟨0,0,0,0,0,z⟩ : U K) = ⟨0,0,0,0,0,z⟩ * y := by
  apply extU <;> simp [mul_unfold, mul, add_comm]

theorem comm_F (z : K) : ⁅(⟨1,0,0,0,0,0⟩ : U K), (⟨0,0,0,0,z,0⟩ : U K)⁆ = ⟨0,0,0,0,0,z⟩ := by
  simp [commutatorElement_def, mul_unfold, inv_unfold, mul, inv]

theorem comm_BC : ⁅(⟨0,1,0,0,0,0⟩ : U K), (⟨0,0,1,0,0,0⟩ : U K)⁆ = ⟨0,0,0,0,1,0⟩ := by
  simp [commutatorElement_def, mul_unfold, inv_unfold, mul, inv]

theorem comm_EA : ⁅(⟨0,0,0,0,1,0⟩ : U K), (⟨1,0,0,0,0,0⟩ : U K)⁆ = ⟨0,0,0,0,0,-1⟩ := by
  simp [commutatorElement_def, mul_unfold, inv_unfold, mul, inv]

theorem class_large : (⊤ : Subgroup (U K)).lowerCentralSeries 2 ≠ ⊥ := by
  intro he
  have hbc : (⟨0,0,0,0,1,0⟩ : U K) ∈ (⊤ : Subgroup (U K)).lowerCentralSeries 1 := by
    rw [← comm_BC, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have ha : (⟨1,0,0,0,0,0⟩ : U K) ∈ (⊤ : Subgroup (U K)) := Subgroup.mem_top _
  have h := Subgroup.commutator_mem_commutator hbc ha
  rw [comm_EA, ← Subgroup.lowerCentralSeries_succ, he, Subgroup.mem_bot] at h
  exact neg_ne_zero.mpr one_ne_zero (congrArg U.f h)

theorem index_two {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {M : Subgroup G} (hm : IsCoatom M) : M.index = 2 := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hm
  have hne : M.index ≠ 1 := fun h => hm.1 (Subgroup.index_eq_one.mp h)
  obtain ⟨k, hk⟩ := IsPGroup.index hG M
  have hd : 2 ∣ Nat.card (G ⧸ M) := by
    change 2 ∣ M.index
    cases k with
    | zero => exact (hne hk).elim
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left _ _
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  let H := Subgroup.zpowers x
  let f := QuotientGroup.mk' M
  have hle : M ≤ H.comap f := QuotientGroup.le_comap_mk' M H
  have hne' : H.comap f ≠ M := by
    intro he
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective M x
    have hym : y ∈ H.comap f := by
      change f y ∈ H
      rw [show f y = x from hy]
      exact Subgroup.mem_zpowers x
    rw [he] at hym
    have hy1 : f y = 1 := by
      change (↑y : G ⧸ M) = 1
      rwa [QuotientGroup.eq_one_iff]
    rw [show f y = x from hy] at hy1
    simp [hy1] at hx
  have ht : H.comap f = ⊤ := hm.2 _ (lt_of_le_of_ne hle (Ne.symm hne'))
  have htop : H = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective M z
    have hym : y ∈ H.comap f := by rw [ht]; exact Subgroup.mem_top _
    change f y ∈ H at hym
    rwa [show f y = z from hy] at hym
  change Nat.card (G ⧸ M) = 2
  rw [← hx, ← Nat.card_zpowers, show Subgroup.zpowers x = ⊤ from htop, Subgroup.card_top]

theorem central_F_mem {M : Subgroup (U K)} (hi : M.index = 2) (z : K) :
    (⟨0,0,0,0,0,z⟩ : U K) ∈ M := by
  let : M.Normal := Subgroup.normal_of_index_eq_two hi
  let : IsCyclic ((U K) ⧸ M) := isCyclic_of_prime_card hi
  rw [← comm_F, ← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' M ⁅(⟨1,0,0,0,0,0⟩ : U K), (⟨0,0,0,0,z,0⟩ : U K)⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm' _ _

theorem centers (M : Subgroup (U K)) (hm : IsCoatom M) :
    (Subgroup.center (↥M)).map M.subtype = Subgroup.center (U K) := by
  have hi := index_two pU hm
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    have hc : ∀ z ∈ M, z * y.val = y.val * z := fun z hz =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨z,hz⟩)
    change y.val ∈ Subgroup.center (U K)
    rw [small_central (M := M) (by rw [hi]; decide) hc]
    exact Subgroup.mem_center_iff.mpr (F_comm _)
  · intro x hx
    have hc := Subgroup.mem_center_iff.mp hx
    have hxM : x ∈ M := by
      rw [small_central (M := ⊤) (by simp) (fun z _ => hc z)]
      exact central_F_mem hi _
    exact ⟨⟨x,hxM⟩, Subgroup.mem_center_iff.mpr (fun z => Subtype.ext (hc z.val)), rfl⟩

end OMA.UT

theorem OMA.solution : type_of% @OMA.S_mo_131045.main := by
  exact ⟨2, Nat.prime_two, OMA.UT.U OMA.UT.K, inferInstance, inferInstance,
    OMA.UT.pU, OMA.UT.class_large, OMA.UT.centers⟩