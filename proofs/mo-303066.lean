import OMAStatements.S_mo_303066
import Mathlib

namespace OMA.S_mo_303066

open scoped TensorProduct

private structure F20 where
  a : ZMod 4
  b : ZMod 5
  deriving DecidableEq

private def pow2 (a : ZMod 4) : ZMod 5 := (2 : ZMod 5) ^ a.val

private lemma pow2_zero : pow2 0 = 1 := by decide
private lemma pow2_one : pow2 1 = 2 := by decide
private lemma pow2_two : pow2 2 = 4 := by decide
private lemma pow2_three : pow2 3 = 3 := by decide

private lemma pow2_add (x y : ZMod 4) : pow2 (x + y) = pow2 x * pow2 y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma pow2_injective : Function.Injective pow2 := by
  decide

private instance : Group F20 where
  mul g h := ⟨g.a + h.a, g.b + pow2 g.a * h.b⟩
  one := ⟨0, 0⟩
  inv g := ⟨-g.a, -(pow2 (-g.a) * g.b)⟩
  mul_assoc g h k := by
    rcases g with ⟨a1, b1⟩; rcases h with ⟨a2, b2⟩; rcases k with ⟨a3, b3⟩
    change F20.mk ((a1 + a2) + a3) ((b1 + pow2 a1 * b2) + pow2 (a1 + a2) * b3) =
      F20.mk (a1 + (a2 + a3)) (b1 + pow2 a1 * (b2 + pow2 a2 * b3))
    congr 1
    · exact add_assoc _ _ _
    · rw [pow2_add]; ring
  one_mul g := by
    rcases g with ⟨a, b⟩
    change F20.mk (0 + a) (0 + pow2 0 * b) = F20.mk a b
    congr 1
    · exact zero_add a
    · rw [pow2_zero, one_mul, zero_add]
  mul_one g := by
    rcases g with ⟨a, b⟩
    change F20.mk (a + 0) (b + pow2 a * 0) = F20.mk a b
    congr 1
    · exact add_zero a
    · rw [mul_zero, add_zero]
  inv_mul_cancel g := by
    rcases g with ⟨a, b⟩
    change F20.mk (-a + a) (-(pow2 (-a) * b) + pow2 (-a) * b) = F20.mk 0 0
    congr 1
    · exact neg_add_cancel a
    · exact neg_add_cancel (pow2 (-a) * b)

private instance : Finite F20 :=
  Finite.of_equiv (ZMod 4 × ZMod 5)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.a, g.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def D10 : Subgroup F20 where
  carrier := {g | g.a = 0 ∨ g.a = 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2
    have h1' : a1 = 0 ∨ a1 = 2 := h1
    have h2' : a2 = 0 ∨ a2 = 2 := h2
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
    · exact Or.inl (by change (0 : ZMod 4) + 0 = 0; decide)
    · exact Or.inr (by change (0 : ZMod 4) + 2 = 2; decide)
    · exact Or.inr (by change (2 : ZMod 4) + 0 = 2; decide)
    · exact Or.inl (by change (2 : ZMod 4) + 2 = 0; decide)
  inv_mem' := by
    rintro ⟨a, b⟩ h
    have h' : a = 0 ∨ a = 2 := h
    rcases h' with rfl | rfl
    · exact Or.inl (by change -(0 : ZMod 4) = 0; decide)
    · exact Or.inr (by change -(2 : ZMod 4) = 2; decide)

private def d10Rot (m : ZMod 5) : D10 := ⟨⟨0, m⟩, Or.inl rfl⟩
private def d10Swap : D10 := ⟨⟨2, 0⟩, Or.inr rfl⟩

private noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  unfold zeta5
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma zeta5_pow_mod (n : ℕ) : zeta5 ^ (n % 5) = zeta5 ^ n := by
  have h := Nat.div_add_mod n 5
  conv_rhs => rw [← h, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]

private lemma zeta5_pow_ne_one {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : zeta5 ^ k ≠ 1 := by
  intro heq
  unfold zeta5 at heq
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨m, hm⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((k : ℂ) / 5) * (2 * Real.pi * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hm
  have hdiv : (k : ℂ) / 5 = (m : ℂ) := mul_right_cancel₀ h2piI hmul
  have hkeq : (k : ℂ) = 5 * (m : ℂ) := by
    have := congrArg (· * (5 : ℂ)) hdiv
    linear_combination this
  have hkz : (k : ℤ) = 5 * m := by
    exact_mod_cast hkeq
  omega

private noncomputable def zpow5 (b : ZMod 5) : ℂ := zeta5 ^ b.val

private lemma zpow5_zero : zpow5 0 = 1 := by
  simp [zpow5]

private lemma zpow5_add (x y : ZMod 5) : zpow5 (x + y) = zpow5 x * zpow5 y := by
  unfold zpow5
  rw [ZMod.val_add, zeta5_pow_mod, pow_add]

private lemma zpow5_ne_one {b : ZMod 5} (hb : b ≠ 0) : zpow5 b ≠ 1 := by
  unfold zpow5
  have h1 : 1 ≤ b.val := by
    have h0 : b.val ≠ 0 := fun h => hb ((ZMod.val_eq_zero b).mp h)
    omega
  have h4 : b.val ≤ 4 := by
    have := ZMod.val_lt b
    omega
  exact zeta5_pow_ne_one h1 h4

private lemma sum_zpow5_mul (d : ZMod 5) :
    (∑ m : ZMod 5, zpow5 (d * m)) = if d = 0 then (5 : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [zpow5_zero]
  · rw [if_neg hd]
    have hmul : zpow5 d * (∑ m : ZMod 5, zpow5 (d * m)) = ∑ m : ZMod 5, zpow5 (d * m) := by
      rw [Finset.mul_sum]
      have hrew : ∀ m : ZMod 5, zpow5 d * zpow5 (d * m) = zpow5 (d * (m + 1)) := by
        intro m
        rw [← zpow5_add]
        congr 1
        ring
      simp_rw [hrew]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod 5)) (fun m => zpow5 (d * m))
    have hne : zpow5 d - 1 ≠ 0 := sub_ne_zero.mpr (zpow5_ne_one hd)
    have hzero : (zpow5 d - 1) * (∑ m : ZMod 5, zpow5 (d * m)) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left hne

private noncomputable def ipow (a : ZMod 4) : ℂ := Complex.I ^ a.val

private lemma ipow_zero : ipow 0 = 1 := by simp [ipow]

private lemma complex_I_pow_four : (Complex.I : ℂ) ^ 4 = 1 := by
  have : (4 : ℕ) = 2 + 2 := rfl
  rw [this, pow_add, Complex.I_sq]
  ring

private lemma complex_I_pow_mod (n : ℕ) : (Complex.I : ℂ) ^ (n % 4) = Complex.I ^ n := by
  have h := Nat.div_add_mod n 4
  conv_rhs => rw [← h, pow_add, pow_mul, complex_I_pow_four, one_pow, one_mul]

private lemma ipow_add (x y : ZMod 4) : ipow (x + y) = ipow x * ipow y := by
  unfold ipow
  rw [ZMod.val_add, complex_I_pow_mod, pow_add]

private noncomputable def repSigma : Representation ℂ F20 ℂ where
  toFun g := ipow g.a • LinearMap.id
  map_one' := by
    apply LinearMap.ext; intro x
    change ipow 0 * x = x
    rw [ipow_zero, one_mul]
  map_mul' g h := by
    apply LinearMap.ext; intro x
    change ipow (g.a + h.a) * x = ipow g.a * (ipow h.a * x)
    rw [ipow_add, mul_assoc]

private noncomputable def repSigma' : Representation ℂ D10 ℂ :=
  repSigma.comp D10.subtype

private lemma isIrreducible_of_one_dim {G : Type*} [Group G] (τ : Representation ℂ G ℂ) :
    Representation.IsIrreducible τ := by
  have : Nontrivial (Subrepresentation τ) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation τ).toSubmodule := trivial
    rw [← h] at h1
    change (1 : ℂ) = 0 at h1
    exact one_ne_zero h1
  refine ⟨fun W => ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    have hne : ∃ w : ℂ, w ∈ W.toSubmodule ∧ w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hWbot
      ext x
      change x ∈ W.toSubmodule ↔ x = 0
      exact ⟨fun hx => hall x hx, fun hx => hx ▸ W.toSubmodule.zero_mem⟩
    rcases hne with ⟨w, hw, hw0⟩
    ext x
    change x ∈ W.toSubmodule ↔ True
    refine iff_true_intro ?_
    have hsmul : (x * w⁻¹) • w ∈ W.toSubmodule := W.toSubmodule.smul_mem (x * w⁻¹) hw
    have heq : (x * w⁻¹) • w = x := by
      simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0]
    rwa [heq] at hsmul

private noncomputable def repRhoFun (g : F20) : (ZMod 4 → ℂ) →ₗ[ℂ] (ZMod 4 → ℂ) where
  toFun v j := zpow5 (pow2 j * g.b) * v (j + g.a)
  map_add' u v := by ext j; simp [mul_add]
  map_smul' c v := by ext j; simp [smul_eq_mul]; ring

private noncomputable def repRho : Representation ℂ F20 (ZMod 4 → ℂ) where
  toFun := repRhoFun
  map_one' := by
    apply LinearMap.ext; intro v; ext j
    change zpow5 (pow2 j * 0) * v (j + 0) = v j
    simp [zpow5_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro v; ext j
    change zpow5 (pow2 j * (g.b + pow2 g.a * h.b)) * v (j + (g.a + h.a)) =
      zpow5 (pow2 j * g.b) * (zpow5 (pow2 (j + g.a) * h.b) * v (j + g.a + h.a))
    rw [pow2_add, ← mul_assoc, ← zpow5_add, add_assoc]
    congr 2
    ring

private lemma isIrreducible_repRho : Representation.IsIrreducible repRho := by
  have : Nontrivial (Subrepresentation repRho) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have h1 : (Pi.single (0 : ZMod 4) (1 : ℂ) : ZMod 4 → ℂ) ∈
        (⊤ : Subrepresentation repRho).toSubmodule := trivial
    rw [← h] at h1
    change (Pi.single (0 : ZMod 4) (1 : ℂ) : ZMod 4 → ℂ) = 0 at h1
    have h0 := congrFun h1 (0 : ZMod 4)
    simp at h0
  refine ⟨fun W => ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    have hne : ∃ v : ZMod 4 → ℂ, v ∈ W.toSubmodule ∧ v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hWbot
      ext x
      change x ∈ W.toSubmodule ↔ x = 0
      exact ⟨fun hx => hall x hx, fun hx => hx ▸ W.toSubmodule.zero_mem⟩
    rcases hne with ⟨v, hv, hv0⟩
    have hex : ∃ k0 : ZMod 4, v k0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    rcases hex with ⟨k0, hk0⟩
    have hek0 : Pi.single k0 (1 : ℂ) ∈ W.toSubmodule := by
      have hproj_mem :
          (∑ m : ZMod 5, zpow5 (-(pow2 k0 * m)) • repRho ⟨0, m⟩ v) ∈ W.toSubmodule :=
        Submodule.sum_mem _ fun m _ =>
          W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule ⟨0, m⟩ hv)
      have hproj_eq :
          (∑ m : ZMod 5, zpow5 (-(pow2 k0 * m)) • repRho ⟨0, m⟩ v) =
            (5 * v k0) • Pi.single k0 (1 : ℂ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ m : ZMod 5,
            zpow5 (-(pow2 k0 * m)) * repRho ⟨0, m⟩ v j =
              zpow5 ((pow2 j - pow2 k0) * m) * v j := by
          intro m
          change zpow5 (-(pow2 k0 * m)) * (zpow5 (pow2 j * m) * v (j + 0)) = _
          rw [add_zero, ← mul_assoc, ← zpow5_add]
          congr 2
          ring
        simp_rw [hterm, ← Finset.sum_mul, sum_zpow5_mul]
        by_cases hj : j = k0
        · subst hj
          simp
        · have hne' : pow2 j - pow2 k0 ≠ 0 :=
            sub_ne_zero.mpr (fun h => hj (pow2_injective h))
          rw [if_neg hne', zero_mul, Pi.single_eq_of_ne hj, mul_zero]
      rw [hproj_eq] at hproj_mem
      have h5v : (5 : ℂ) * v k0 ≠ 0 := mul_ne_zero (by norm_num) hk0
      have hsc := W.toSubmodule.smul_mem ((5 * v k0)⁻¹) hproj_mem
      rwa [smul_smul, inv_mul_cancel₀ h5v, one_smul] at hsc
    have hall_e : ∀ k : ZMod 4, Pi.single k (1 : ℂ) ∈ W.toSubmodule := by
      intro k
      have hact := W.apply_mem_toSubmodule ⟨k0 - k, 0⟩ hek0
      have heq : repRho ⟨k0 - k, 0⟩ (Pi.single k0 (1 : ℂ)) = Pi.single k (1 : ℂ) := by
        ext j
        change zpow5 (pow2 j * 0) * (Pi.single k0 (1 : ℂ) : ZMod 4 → ℂ) (j + (k0 - k)) =
          (Pi.single k (1 : ℂ) : ZMod 4 → ℂ) j
        rw [mul_zero, zpow5_zero, one_mul]
        by_cases hjk : j = k
        · subst hjk
          have : j + (k0 - j) = k0 := by ring
          rw [this, Pi.single_eq_same, Pi.single_eq_same]
        · have hne' : j + (k0 - k) ≠ k0 := by
            intro h
            apply hjk
            linear_combination h
          rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hjk]
      rwa [heq] at hact
    ext x
    change x ∈ W.toSubmodule ↔ True
    refine iff_true_intro ?_
    have hx : x = ∑ k : ZMod 4, x k • Pi.single k (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun k _ => W.toSubmodule.smul_mem (x k) (hall_e k)

private noncomputable def repRho1Fun (g : D10) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v i :=
    match i with
    | ⟨0, _⟩ => zpow5 (1 * g.1.b) * v (if g.1.a = 0 then 0 else 1)
    | ⟨1, _⟩ => zpow5 (4 * g.1.b) * v (if g.1.a = 0 then 1 else 0)
  map_add' u v := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

private noncomputable def repRho1' : Representation ℂ D10 (Fin 2 → ℂ) where
  toFun := repRho1Fun
  map_one' := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i
    · change zpow5 (1 * 0) * v (if (0 : ZMod 4) = 0 then 0 else 1) = v 0
      simp [zpow5_zero]
    · change zpow5 (4 * 0) * v (if (0 : ZMod 4) = 0 then 1 else 0) = v 1
      simp [zpow5_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro v; ext i
    rcases g with ⟨⟨ag, bg⟩, hag⟩
    rcases h with ⟨⟨ah, bh⟩, hah⟩
    have hag' : ag = 0 ∨ ag = 2 := hag
    have hah' : ah = 0 ∨ ah = 2 := hah
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    have h44 : (4 : ZMod 5) * 4 = 1 := by decide
    rcases hag' with rfl | rfl <;> rcases hah' with rfl | rfl <;> fin_cases i
    · change zpow5 (1 * (bg + pow2 0 * bh)) * v (if (0 : ZMod 4) + 0 = 0 then 0 else 1) =
        zpow5 (1 * bg) * (zpow5 (1 * bh) * v (if (0 : ZMod 4) = 0 then 0 else 1))
      rw [← mul_assoc, ← zpow5_add, pow2_zero, zero_add]; congr 2; ring
    · change zpow5 (4 * (bg + pow2 0 * bh)) * v (if (0 : ZMod 4) + 0 = 0 then 1 else 0) =
        zpow5 (4 * bg) * (zpow5 (4 * bh) * v (if (0 : ZMod 4) = 0 then 1 else 0))
      rw [← mul_assoc, ← zpow5_add, pow2_zero, zero_add]; congr 2; ring
    · change zpow5 (1 * (bg + pow2 0 * bh)) * v (if (0 : ZMod 4) + 2 = 0 then 0 else 1) =
        zpow5 (1 * bg) * (zpow5 (1 * bh) * v (if (2 : ZMod 4) = 0 then 0 else 1))
      rw [← mul_assoc, ← zpow5_add, pow2_zero, zero_add]; congr 2; ring
    · change zpow5 (4 * (bg + pow2 0 * bh)) * v (if (0 : ZMod 4) + 2 = 0 then 1 else 0) =
        zpow5 (4 * bg) * (zpow5 (4 * bh) * v (if (2 : ZMod 4) = 0 then 1 else 0))
      rw [← mul_assoc, ← zpow5_add, pow2_zero, zero_add]; congr 2; ring
    · change zpow5 (1 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 0 = 0 then 0 else 1) =
        zpow5 (1 * bg) * (repRho1Fun ⟨⟨0, bh⟩, hah⟩ v (if (2 : ZMod 4) = 0 then 0 else 1))
      rw [if_neg h20]
      change zpow5 (1 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 0 = 0 then 0 else 1) =
        zpow5 (1 * bg) * (zpow5 (4 * bh) * v (if (0 : ZMod 4) = 0 then 1 else 0))
      rw [← mul_assoc, ← zpow5_add, pow2_two, add_zero, if_neg h20, if_pos rfl]; congr 2; ring
    · change zpow5 (4 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 0 = 0 then 1 else 0) =
        zpow5 (4 * bg) * (repRho1Fun ⟨⟨0, bh⟩, hah⟩ v (if (2 : ZMod 4) = 0 then 1 else 0))
      rw [if_neg h20]
      change zpow5 (4 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 0 = 0 then 1 else 0) =
        zpow5 (4 * bg) * (zpow5 (1 * bh) * v (if (0 : ZMod 4) = 0 then 0 else 1))
      rw [← mul_assoc, ← zpow5_add, pow2_two, add_zero, if_neg h20, if_pos rfl]
      congr 2; linear_combination bh * h44
    · change zpow5 (1 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 2 = 0 then 0 else 1) =
        zpow5 (1 * bg) * (repRho1Fun ⟨⟨2, bh⟩, hah⟩ v (if (2 : ZMod 4) = 0 then 0 else 1))
      rw [if_neg h20, h22]
      change zpow5 (1 * (bg + pow2 2 * bh)) * v (if (0 : ZMod 4) = 0 then 0 else 1) =
        zpow5 (1 * bg) * (zpow5 (4 * bh) * v (if (2 : ZMod 4) = 0 then 1 else 0))
      rw [← mul_assoc, ← zpow5_add, pow2_two, if_pos rfl, if_neg h20]; congr 2; ring
    · change zpow5 (4 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 2 = 0 then 1 else 0) =
        zpow5 (4 * bg) * (repRho1Fun ⟨⟨2, bh⟩, hah⟩ v (if (2 : ZMod 4) = 0 then 1 else 0))
      rw [if_neg h20, h22]
      change zpow5 (4 * (bg + pow2 2 * bh)) * v (if (0 : ZMod 4) = 0 then 1 else 0) =
        zpow5 (4 * bg) * (zpow5 (1 * bh) * v (if (2 : ZMod 4) = 0 then 0 else 1))
      rw [← mul_assoc, ← zpow5_add, pow2_two, if_pos rfl, if_neg h20]
      congr 2; linear_combination bh * h44

private noncomputable def repRho2Fun (g : D10) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v i :=
    match i with
    | ⟨0, _⟩ => zpow5 (2 * g.1.b) * v (if g.1.a = 0 then 0 else 1)
    | ⟨1, _⟩ => zpow5 (3 * g.1.b) * v (if g.1.a = 0 then 1 else 0)
  map_add' u v := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

private noncomputable def repRho2' : Representation ℂ D10 (Fin 2 → ℂ) where
  toFun := repRho2Fun
  map_one' := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i
    · change zpow5 (2 * 0) * v (if (0 : ZMod 4) = 0 then 0 else 1) = v 0
      simp [zpow5_zero]
    · change zpow5 (3 * 0) * v (if (0 : ZMod 4) = 0 then 1 else 0) = v 1
      simp [zpow5_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro v; ext i
    rcases g with ⟨⟨ag, bg⟩, hag⟩
    rcases h with ⟨⟨ah, bh⟩, hah⟩
    have hag' : ag = 0 ∨ ag = 2 := hag
    have hah' : ah = 0 ∨ ah = 2 := hah
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    have h24 : (2 : ZMod 5) * 4 = 3 := by decide
    have h34 : (3 : ZMod 5) * 4 = 2 := by decide
    rcases hag' with rfl | rfl <;> rcases hah' with rfl | rfl <;> fin_cases i
    · change zpow5 (2 * (bg + pow2 0 * bh)) * v (if (0 : ZMod 4) + 0 = 0 then 0 else 1) =
        zpow5 (2 * bg) * (zpow5 (2 * bh) * v (if (0 : ZMod 4) = 0 then 0 else 1))
      rw [← mul_assoc, ← zpow5_add, pow2_zero, zero_add]; congr 2; ring
    · change zpow5 (3 * (bg + pow2 0 * bh)) * v (if (0 : ZMod 4) + 0 = 0 then 1 else 0) =
        zpow5 (3 * bg) * (zpow5 (3 * bh) * v (if (0 : ZMod 4) = 0 then 1 else 0))
      rw [← mul_assoc, ← zpow5_add, pow2_zero, zero_add]; congr 2; ring
    · change zpow5 (2 * (bg + pow2 0 * bh)) * v (if (0 : ZMod 4) + 2 = 0 then 0 else 1) =
        zpow5 (2 * bg) * (zpow5 (2 * bh) * v (if (2 : ZMod 4) = 0 then 0 else 1))
      rw [← mul_assoc, ← zpow5_add, pow2_zero, zero_add]; congr 2; ring
    · change zpow5 (3 * (bg + pow2 0 * bh)) * v (if (0 : ZMod 4) + 2 = 0 then 1 else 0) =
        zpow5 (3 * bg) * (zpow5 (3 * bh) * v (if (2 : ZMod 4) = 0 then 1 else 0))
      rw [← mul_assoc, ← zpow5_add, pow2_zero, zero_add]; congr 2; ring
    · change zpow5 (2 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 0 = 0 then 0 else 1) =
        zpow5 (2 * bg) * (repRho2Fun ⟨⟨0, bh⟩, hah⟩ v (if (2 : ZMod 4) = 0 then 0 else 1))
      rw [if_neg h20]
      change zpow5 (2 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 0 = 0 then 0 else 1) =
        zpow5 (2 * bg) * (zpow5 (3 * bh) * v (if (0 : ZMod 4) = 0 then 1 else 0))
      rw [← mul_assoc, ← zpow5_add, pow2_two, add_zero, if_neg h20, if_pos rfl]
      congr 2; linear_combination bh * h24
    · change zpow5 (3 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 0 = 0 then 1 else 0) =
        zpow5 (3 * bg) * (repRho2Fun ⟨⟨0, bh⟩, hah⟩ v (if (2 : ZMod 4) = 0 then 1 else 0))
      rw [if_neg h20]
      change zpow5 (3 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 0 = 0 then 1 else 0) =
        zpow5 (3 * bg) * (zpow5 (2 * bh) * v (if (0 : ZMod 4) = 0 then 0 else 1))
      rw [← mul_assoc, ← zpow5_add, pow2_two, add_zero, if_neg h20, if_pos rfl]
      congr 2; linear_combination bh * h34
    · change zpow5 (2 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 2 = 0 then 0 else 1) =
        zpow5 (2 * bg) * (repRho2Fun ⟨⟨2, bh⟩, hah⟩ v (if (2 : ZMod 4) = 0 then 0 else 1))
      rw [if_neg h20, h22]
      change zpow5 (2 * (bg + pow2 2 * bh)) * v (if (0 : ZMod 4) = 0 then 0 else 1) =
        zpow5 (2 * bg) * (zpow5 (3 * bh) * v (if (2 : ZMod 4) = 0 then 1 else 0))
      rw [← mul_assoc, ← zpow5_add, pow2_two, if_pos rfl, if_neg h20]
      congr 2; linear_combination bh * h24
    · change zpow5 (3 * (bg + pow2 2 * bh)) * v (if (2 : ZMod 4) + 2 = 0 then 1 else 0) =
        zpow5 (3 * bg) * (repRho2Fun ⟨⟨2, bh⟩, hah⟩ v (if (2 : ZMod 4) = 0 then 1 else 0))
      rw [if_neg h20, h22]
      change zpow5 (3 * (bg + pow2 2 * bh)) * v (if (0 : ZMod 4) = 0 then 1 else 0) =
        zpow5 (3 * bg) * (zpow5 (2 * bh) * v (if (2 : ZMod 4) = 0 then 0 else 1))
      rw [← mul_assoc, ← zpow5_add, pow2_two, if_pos rfl, if_neg h20]
      congr 2; linear_combination bh * h34

private lemma isIrreducible_two_dim (τ : Representation ℂ D10 (Fin 2 → ℂ))
    (c0 c1 : ZMod 5) (hcne : c0 ≠ c1)
    (hrot : ∀ (m : ZMod 5) (v : Fin 2 → ℂ),
      τ (d10Rot m) v 0 = zpow5 (c0 * m) * v 0 ∧
      τ (d10Rot m) v 1 = zpow5 (c1 * m) * v 1)
    (hswap : ∀ (v : Fin 2 → ℂ),
      τ d10Swap v 0 = v 1 ∧ τ d10Swap v 1 = v 0) :
    Representation.IsIrreducible τ := by
  let e2 : Fin 2 → (Fin 2 → ℂ) := fun i => Pi.single i (1 : ℂ)
  have : Nontrivial (Subrepresentation τ) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have h1 : e2 0 ∈ (⊤ : Subrepresentation τ).toSubmodule := trivial
    rw [← h] at h1
    change e2 0 = 0 at h1
    have h0 := congrFun h1 (0 : Fin 2)
    simp [e2] at h0
  refine ⟨fun W => ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    have hne : ∃ v : Fin 2 → ℂ, v ∈ W.toSubmodule ∧ v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hWbot
      ext x
      change x ∈ W.toSubmodule ↔ x = 0
      exact ⟨fun hx => hall x hx, fun hx => hx ▸ W.toSubmodule.zero_mem⟩
    rcases hne with ⟨v, hv, hv0⟩
    have hproj0 : (5 * v 0) • e2 0 ∈ W.toSubmodule := by
      have hm : (∑ m : ZMod 5, zpow5 (-(c0 * m)) • τ (d10Rot m) v) ∈ W.toSubmodule :=
        Submodule.sum_mem _ fun m _ =>
          W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule (d10Rot m) hv)
      convert hm using 1
      ext i
      fin_cases i
      · change (5 * v 0) * e2 0 0 = ∑ m : ZMod 5, zpow5 (-(c0 * m)) * τ (d10Rot m) v 0
        have ht : ∀ m : ZMod 5, zpow5 (-(c0 * m)) * τ (d10Rot m) v 0 = v 0 := by
          intro m
          rw [(hrot m v).1, ← mul_assoc, ← zpow5_add, neg_add_cancel, zpow5_zero, one_mul]
        simp_rw [ht]
        simp [e2]
      · change (5 * v 0) * e2 0 1 = ∑ m : ZMod 5, zpow5 (-(c0 * m)) * τ (d10Rot m) v 1
        have ht : ∀ m : ZMod 5,
            zpow5 (-(c0 * m)) * τ (d10Rot m) v 1 = zpow5 ((c1 - c0) * m) * v 1 := by
          intro m
          rw [(hrot m v).2, ← mul_assoc, ← zpow5_add]
          congr 2; ring
        simp_rw [ht, ← Finset.sum_mul, sum_zpow5_mul]
        rw [if_neg (sub_ne_zero.mpr hcne.symm), zero_mul]
        simp [e2]
    have hproj1 : (5 * v 1) • e2 1 ∈ W.toSubmodule := by
      have hm : (∑ m : ZMod 5, zpow5 (-(c1 * m)) • τ (d10Rot m) v) ∈ W.toSubmodule :=
        Submodule.sum_mem _ fun m _ =>
          W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule (d10Rot m) hv)
      convert hm using 1
      ext i
      fin_cases i
      · change (5 * v 1) * e2 1 0 = ∑ m : ZMod 5, zpow5 (-(c1 * m)) * τ (d10Rot m) v 0
        have ht : ∀ m : ZMod 5,
            zpow5 (-(c1 * m)) * τ (d10Rot m) v 0 = zpow5 ((c0 - c1) * m) * v 0 := by
          intro m
          rw [(hrot m v).1, ← mul_assoc, ← zpow5_add]
          congr 2; ring
        simp_rw [ht, ← Finset.sum_mul, sum_zpow5_mul]
        rw [if_neg (sub_ne_zero.mpr hcne), zero_mul]
        simp [e2]
      · change (5 * v 1) * e2 1 1 = ∑ m : ZMod 5, zpow5 (-(c1 * m)) * τ (d10Rot m) v 1
        have ht : ∀ m : ZMod 5, zpow5 (-(c1 * m)) * τ (d10Rot m) v 1 = v 1 := by
          intro m
          rw [(hrot m v).2, ← mul_assoc, ← zpow5_add, neg_add_cancel, zpow5_zero, one_mul]
        simp_rw [ht]
        simp [e2]
    have hswap01 : τ d10Swap (e2 0) = e2 1 := by
      ext i; fin_cases i
      · change τ d10Swap (e2 0) 0 = e2 1 0
        rw [(hswap _).1]; simp [e2]
      · change τ d10Swap (e2 0) 1 = e2 1 1
        rw [(hswap _).2]; simp [e2]
    have hswap10 : τ d10Swap (e2 1) = e2 0 := by
      ext i; fin_cases i
      · change τ d10Swap (e2 1) 0 = e2 0 0
        rw [(hswap _).1]; simp [e2]
      · change τ d10Swap (e2 1) 1 = e2 0 1
        rw [(hswap _).2]; simp [e2]
    have he01 : e2 0 ∈ W.toSubmodule ∧ e2 1 ∈ W.toSubmodule := by
      by_cases hv00 : v 0 ≠ 0
      · have h5v : (5 : ℂ) * v 0 ≠ 0 := mul_ne_zero (by norm_num) hv00
        have he0 : e2 0 ∈ W.toSubmodule := by
          have := W.toSubmodule.smul_mem ((5 * v 0)⁻¹) hproj0
          rwa [smul_smul, inv_mul_cancel₀ h5v, one_smul] at this
        have he1 : e2 1 ∈ W.toSubmodule := by
          have := W.apply_mem_toSubmodule d10Swap he0
          rwa [hswap01] at this
        exact ⟨he0, he1⟩
      · push Not at hv00
        have hv10 : v 1 ≠ 0 := by
          intro h1
          apply hv0
          ext i; fin_cases i <;> assumption
        have h5v : (5 : ℂ) * v 1 ≠ 0 := mul_ne_zero (by norm_num) hv10
        have he1 : e2 1 ∈ W.toSubmodule := by
          have := W.toSubmodule.smul_mem ((5 * v 1)⁻¹) hproj1
          rwa [smul_smul, inv_mul_cancel₀ h5v, one_smul] at this
        have he0 : e2 0 ∈ W.toSubmodule := by
          have := W.apply_mem_toSubmodule d10Swap he1
          rwa [hswap10] at this
        exact ⟨he0, he1⟩
    ext x
    change x ∈ W.toSubmodule ↔ True
    refine iff_true_intro ?_
    have hx : x = x 0 • e2 0 + x 1 • e2 1 := by
      ext i; fin_cases i <;> simp [e2]
    rw [hx]
    exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ he01.1) (W.toSubmodule.smul_mem _ he01.2)

private lemma isIrreducible_repRho1' : Representation.IsIrreducible repRho1' := by
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  exact isIrreducible_two_dim repRho1' 1 4 (by decide)
    (fun m v => ⟨by simp [repRho1', repRho1Fun, d10Rot], by simp [repRho1', repRho1Fun, d10Rot]⟩)
    (fun v => ⟨by change zpow5 (1 * 0) * v (if (2 : ZMod 4) = 0 then 0 else 1) = v 1
                  rw [if_neg h20]; simp [zpow5_zero],
               by change zpow5 (4 * 0) * v (if (2 : ZMod 4) = 0 then 1 else 0) = v 0
                  rw [if_neg h20]; simp [zpow5_zero]⟩)

private lemma isIrreducible_repRho2' : Representation.IsIrreducible repRho2' := by
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  exact isIrreducible_two_dim repRho2' 2 3 (by decide)
    (fun m v => ⟨by simp [repRho2', repRho2Fun, d10Rot], by simp [repRho2', repRho2Fun, d10Rot]⟩)
    (fun v => ⟨by change zpow5 (2 * 0) * v (if (2 : ZMod 4) = 0 then 0 else 1) = v 1
                  rw [if_neg h20]; simp [zpow5_zero],
               by change zpow5 (3 * 0) * v (if (2 : ZMod 4) = 0 then 1 else 0) = v 0
                  rw [if_neg h20]; simp [zpow5_zero]⟩)

private noncomputable def rhoSplitEquiv :
    Representation.Equiv (repRho.comp D10.subtype) (repRho1'.prod repRho2') where
  toFun v := (![v 0, v 2], ![v 1, v 3])
  invFun p j :=
    match j with
    | 0 => p.1 0
    | 1 => p.2 0
    | 2 => p.1 1
    | 3 => p.2 1
  map_add' u v := by
    ext i <;> fin_cases i <;> simp
  map_smul' c v := by
    ext i <;> fin_cases i <;> simp
  left_inv v := by
    ext j; fin_cases j <;> rfl
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext i <;> fin_cases i <;> rfl
  isIntertwining' g := by
    apply LinearMap.ext; intro v
    rcases g with ⟨⟨ag, bg⟩, hag⟩
    have hag' : ag = 0 ∨ ag = 2 := hag
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    have h12 : (1 : ZMod 4) + 2 = 3 := by decide
    have h32 : (3 : ZMod 4) + 2 = 1 := by decide
    apply Prod.ext <;> ext i
    · rcases hag' with rfl | rfl <;> fin_cases i
      · change zpow5 (pow2 0 * bg) * v (0 + 0) =
          zpow5 (1 * bg) * (![v 0, v 2] (if (0 : ZMod 4) = 0 then 0 else 1))
        simp [pow2_zero]
      · change zpow5 (pow2 2 * bg) * v (2 + 0) =
          zpow5 (4 * bg) * (![v 0, v 2] (if (0 : ZMod 4) = 0 then 1 else 0))
        simp [pow2_two]
      · change zpow5 (pow2 0 * bg) * v (0 + 2) =
          zpow5 (1 * bg) * (![v 0, v 2] (if (2 : ZMod 4) = 0 then 0 else 1))
        rw [if_neg h20]; simp [pow2_zero]
      · change zpow5 (pow2 2 * bg) * v (2 + 2) =
          zpow5 (4 * bg) * (![v 0, v 2] (if (2 : ZMod 4) = 0 then 1 else 0))
        rw [if_neg h20, h22]; simp [pow2_two]
    · rcases hag' with rfl | rfl <;> fin_cases i
      · change zpow5 (pow2 1 * bg) * v (1 + 0) =
          zpow5 (2 * bg) * (![v 1, v 3] (if (0 : ZMod 4) = 0 then 0 else 1))
        simp [pow2_one]
      · change zpow5 (pow2 3 * bg) * v (3 + 0) =
          zpow5 (3 * bg) * (![v 1, v 3] (if (0 : ZMod 4) = 0 then 1 else 0))
        simp [pow2_three]
      · change zpow5 (pow2 1 * bg) * v (1 + 2) =
          zpow5 (2 * bg) * (![v 1, v 3] (if (2 : ZMod 4) = 0 then 0 else 1))
        rw [if_neg h20, h12]; simp [pow2_one]
      · change zpow5 (pow2 3 * bg) * v (3 + 2) =
          zpow5 (3 * bg) * (![v 1, v 3] (if (2 : ZMod 4) = 0 then 1 else 0))
        rw [if_neg h20, h32]; simp [pow2_three]

private abbrev e4 (k : ZMod 4) : ZMod 4 → ℂ := Pi.single k (1 : ℂ)

private lemma repRho_e4 (g : F20) (k : ZMod 4) :
    repRho g (e4 k) = zpow5 (pow2 (k - g.a) * g.b) • e4 (k - g.a) := by
  ext j
  change zpow5 (pow2 j * g.b) * e4 k (j + g.a) =
    zpow5 (pow2 (k - g.a) * g.b) * e4 (k - g.a) j
  by_cases h : j = k - g.a
  · subst h
    have hsum : k - g.a + g.a = k := sub_add_cancel k g.a
    rw [hsum]
    simp [e4]
  · have hne : j + g.a ≠ k := fun heq => h (eq_sub_of_add_eq heq)
    simp [e4, Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

private noncomputable def antiVec : (ZMod 4 → ℂ) ⊗[ℂ] (ZMod 4 → ℂ) :=
  (e4 0 ⊗ₜ[ℂ] e4 2 - e4 2 ⊗ₜ[ℂ] e4 0) +
    Complex.I • (e4 1 ⊗ₜ[ℂ] e4 3 - e4 3 ⊗ₜ[ℂ] e4 1)

private lemma antiVec_mem : antiVec ∈ (antisymmSubrep repRho).toSubmodule := by
  change antiVec ∈ LinearMap.ker ((TensorProduct.comm ℂ (ZMod 4 → ℂ) (ZMod 4 → ℂ)).toLinearMap +
    LinearMap.id)
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
  unfold antiVec
  simp only [map_add, map_sub, map_smul, TensorProduct.comm_tmul, smul_sub]
  abel

private lemma antiVec_ne_zero : antiVec ≠ 0 := by
  intro h
  let bil : (ZMod 4 → ℂ) →ₗ[ℂ] (ZMod 4 → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun u v => u 0 * v 2)
      (fun u1 u2 v => by simp only [Pi.add_apply]; ring)
      (fun c u v => by simp [smul_eq_mul]; ring)
      (fun u v1 v2 => by simp only [Pi.add_apply]; ring)
      (fun c u v => by simp [smul_eq_mul]; ring)
  let ev := TensorProduct.lift bil
  have hval : ev antiVec = 0 := by rw [h, map_zero]
  have h1 : ev antiVec = 1 := by
    have h20 : (0 : ZMod 4) ≠ 2 := by decide
    have h10 : (0 : ZMod 4) ≠ 1 := by decide
    have h30 : (0 : ZMod 4) ≠ 3 := by decide
    unfold antiVec ev
    simp [bil, e4, Pi.single_eq_of_ne h20, Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h30]
  exact one_ne_zero (h1.symm.trans hval)

private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  decide +revert

private lemma antiVec_action (g : F20) :
    (repRho.tprod repRho) g antiVec = ipow g.a • antiVec := by
  have hpair : ∀ k : ZMod 4,
      (repRho.tprod repRho) g (e4 k ⊗ₜ[ℂ] e4 (k + 2)) =
        e4 (k - g.a) ⊗ₜ[ℂ] e4 (k + 2 - g.a) := by
    intro k
    change TensorProduct.map (repRho g) (repRho g) (e4 k ⊗ₜ[ℂ] e4 (k + 2)) = _
    rw [TensorProduct.map_tmul, repRho_e4, repRho_e4, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_smul, ← zpow5_add]
    have hsum0 : pow2 (k + 2 - g.a) * g.b + pow2 (k - g.a) * g.b = 0 := by
      have h2 : k + 2 - g.a = (k - g.a) + 2 := by ring
      rw [h2, pow2_add, pow2_two]
      have h5 : (4 : ZMod 5) + 1 = 0 := by decide
      calc pow2 (k - g.a) * 4 * g.b + pow2 (k - g.a) * g.b
          = pow2 (k - g.a) * ((4 + 1) * g.b) := by ring
        _ = 0 := by rw [h5, zero_mul, mul_zero]
    rw [hsum0, zpow5_zero, one_smul]
  have h02 : (repRho.tprod repRho) g (e4 0 ⊗ₜ[ℂ] e4 2) =
      e4 (0 - g.a) ⊗ₜ[ℂ] e4 (2 - g.a) := by
    simpa using hpair 0
  have h20 : (repRho.tprod repRho) g (e4 2 ⊗ₜ[ℂ] e4 0) =
      e4 (2 - g.a) ⊗ₜ[ℂ] e4 (0 - g.a) := by
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    simpa [h22] using hpair 2
  have h13 : (repRho.tprod repRho) g (e4 1 ⊗ₜ[ℂ] e4 3) =
      e4 (1 - g.a) ⊗ₜ[ℂ] e4 (3 - g.a) := by
    have h12 : (1 : ZMod 4) + 2 = 3 := by decide
    simpa [h12] using hpair 1
  have h31 : (repRho.tprod repRho) g (e4 3 ⊗ₜ[ℂ] e4 1) =
      e4 (3 - g.a) ⊗ₜ[ℂ] e4 (1 - g.a) := by
    have h32 : (3 : ZMod 4) + 2 = 1 := by decide
    simpa [h32] using hpair 3
  unfold antiVec
  simp only [map_add, map_sub, map_smul, h02, h20, h13, h31]
  rcases g with ⟨a, b⟩
  rcases zmod4_cases a with rfl | rfl | rfl | rfl
  · simp only [sub_zero, ipow, ZMod.val_zero, pow_zero, one_smul]
  · have h01 : (0 : ZMod 4) - 1 = 3 := by decide
    have h21 : (2 : ZMod 4) - 1 = 1 := by decide
    have h11 : (1 : ZMod 4) - 1 = 0 := by decide
    have h31' : (3 : ZMod 4) - 1 = 2 := by decide
    have hip1 : ipow 1 = Complex.I := by
      have hv : (1 : ZMod 4).val = 1 := by decide
      rw [ipow, hv, pow_one]
    rw [h01, h21, h11, h31', hip1, smul_add, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
      smul_sub]
    abel
  · have h02' : (0 : ZMod 4) - 2 = 2 := by decide
    have h22' : (2 : ZMod 4) - 2 = 0 := by decide
    have h12' : (1 : ZMod 4) - 2 = 3 := by decide
    have h32' : (3 : ZMod 4) - 2 = 1 := by decide
    have hip2 : ipow 2 = -1 := by
      have hv : (2 : ZMod 4).val = 2 := by decide
      rw [ipow, hv, Complex.I_sq]
    have hneg : ∀ z : (ZMod 4 → ℂ) ⊗[ℂ] (ZMod 4 → ℂ), (-1 : ℂ) • z = -z := fun z => by module
    rw [h02', h22', h12', h32', hip2, hneg, neg_add, smul_sub, smul_sub]
    abel
  · have h03 : (0 : ZMod 4) - 3 = 1 := by decide
    have h23 : (2 : ZMod 4) - 3 = 3 := by decide
    have h13' : (1 : ZMod 4) - 3 = 2 := by decide
    have h33 : (3 : ZMod 4) - 3 = 0 := by decide
    have hip3 : ipow 3 = -Complex.I := by
      have hv : (3 : ZMod 4).val = 3 := by decide
      rw [ipow, hv, pow_succ, Complex.I_sq]; ring
    rw [h03, h23, h13', h33, hip3, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul, neg_smul, smul_sub, smul_sub]
    abel

private noncomputable def sigmaEmbed :
    repSigma.IntertwiningMap (antisymmSubrep repRho).toRepresentation where
  toFun c := c • ⟨antiVec, antiVec_mem⟩
  map_add' x y := add_smul x y _
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul, mul_smul]
  isIntertwining' g := by
    apply LinearMap.ext; intro x
    apply Subtype.ext
    change (ipow g.a * x) • antiVec = (repRho.tprod repRho) g (x • antiVec)
    rw [map_smul, antiVec_action, smul_smul, mul_comm]

private lemma sigmaEmbed_injective : Function.Injective sigmaEmbed := by
  intro x y hxy
  have hval : x • antiVec = y • antiVec := congrArg Subtype.val hxy
  have hsub : (x - y) • antiVec = 0 := by
    rw [sub_eq_add_neg, add_smul, neg_smul, hval, add_neg_cancel]
  rcases smul_eq_zero.mp hsub with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 antiVec_ne_zero

private lemma no_injective_map_to_tprod :
    ¬ ∃ f : repSigma'.IntertwiningMap (repRho1'.tprod repRho2'), Function.Injective f := by
  rintro ⟨f, hfinj⟩
  let w : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) := f 1
  have hw0 : w ≠ 0 := by
    intro h
    have h0 : f 1 = f 0 := by rw [map_zero]; exact h
    exact one_ne_zero (hfinj h0)
  let r : D10 := ⟨⟨0, 1⟩, Or.inl rfl⟩
  have hfix : (repRho1'.tprod repRho2') r w = w := by
    have hint := LinearMap.congr_fun (f.isIntertwining' r) (1 : ℂ)
    have hsig : repSigma' r (1 : ℂ) = 1 := by
      change ipow 0 * 1 = 1
      rw [ipow_zero, one_mul]
    simpa [w, hsig] using hint.symm
  let coord (i j : Fin 2) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun u v => u i * v j)
      (fun u1 u2 v => by simp only [Pi.add_apply]; ring)
      (fun c u v => by simp [smul_eq_mul]; ring)
      (fun u v1 v2 => by simp only [Pi.add_apply]; ring)
      (fun c u v => by simp [smul_eq_mul]; ring))
  have hcoord_act : ∀ (i j : Fin 2) (t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)),
      coord i j ((repRho1'.tprod repRho2') r t) =
        zpow5 ((if i = 0 then (1 : ZMod 5) else 4) + (if j = 0 then (2 : ZMod 5) else 3)) *
          coord i j t := by
    intro i j t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      change (repRho1' r u i) * (repRho2' r v j) = _
      fin_cases i <;> fin_cases j <;>
        simp [coord, repRho1', repRho1Fun, repRho2', repRho2Fun, r, zpow5_add] <;> ring
    | add x y hx hy =>
      simp only [map_add, hx, hy, mul_add]
  have hcoord_zero : ∀ i j : Fin 2, coord i j w = 0 := by
    intro i j
    have heq := congrArg (coord i j) hfix
    rw [hcoord_act] at heq
    have hne : zpow5 ((if i = 0 then (1 : ZMod 5) else 4) +
        (if j = 0 then (2 : ZMod 5) else 3)) - 1 ≠ 0 := by
      refine sub_ne_zero.mpr (zpow5_ne_one ?_)
      fin_cases i <;> fin_cases j <;> decide
    have hmul : (zpow5 ((if i = 0 then (1 : ZMod 5) else 4) +
        (if j = 0 then (2 : ZMod 5) else 3)) - 1) * coord i j w = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hdecomp : ∀ t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ),
      t = ∑ i : Fin 2, ∑ j : Fin 2,
        coord i j t • (Pi.single i (1 : ℂ) ⊗ₜ[ℂ] Pi.single j (1 : ℂ)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      have hu : u = ∑ i : Fin 2, u i • Pi.single i (1 : ℂ) := by
        ext k; fin_cases k <;> simp [Fin.sum_univ_two]
      have hv : v = ∑ j : Fin 2, v j • Pi.single j (1 : ℂ) := by
        ext k; fin_cases k <;> simp [Fin.sum_univ_two]
      conv_lhs => rw [hu, hv]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
      simp only [coord, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      exact (TensorProduct.smul_tmul' _ _ _).symm
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      simp only [map_add, add_smul, Finset.sum_add_distrib]
  have hw_eq_0 : w = 0 := by
    rw [hdecomp w]
    simp [hcoord_zero]
  exact hw0 hw_eq_0

end OMA.S_mo_303066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303066.main) := by
  intro hmain
  have hres := hmain
    OMA.S_mo_303066.F20 OMA.S_mo_303066.D10
    ℂ (ZMod 4 → ℂ) ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)
    OMA.S_mo_303066.repSigma OMA.S_mo_303066.repRho
    OMA.S_mo_303066.repSigma' OMA.S_mo_303066.repRho1' OMA.S_mo_303066.repRho2'
    (OMA.S_mo_303066.isIrreducible_of_one_dim OMA.S_mo_303066.repSigma)
    OMA.S_mo_303066.isIrreducible_repRho
    (OMA.S_mo_303066.isIrreducible_of_one_dim OMA.S_mo_303066.repSigma')
    OMA.S_mo_303066.isIrreducible_repRho1'
    OMA.S_mo_303066.isIrreducible_repRho2'
    ⟨Representation.Equiv.refl _⟩
    ⟨OMA.S_mo_303066.rhoSplitEquiv⟩
    ⟨OMA.S_mo_303066.sigmaEmbed, OMA.S_mo_303066.sigmaEmbed_injective⟩
  exact OMA.S_mo_303066.no_injective_map_to_tprod hres
