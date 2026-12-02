import OMAStatements.S_mo_323581

/-!
# Disproof of `mo-323581`

We refute the statement `∀ (R : Type) [CommRing R], HasACCRadical R → HasACCRadical (PowerSeries R)`
by constructing a commutative 0-dimensional local ring `SqFreeRing` whose unique prime ideal is
nil (every element with zero constant term is nilpotent), while `PowerSeries SqFreeRing` admits a
strictly ascending chain of radical ideals.

Specifically, `SqFreeRing` is the rational squarefree polynomial algebra `Finset (ℕ × ℕ) →₀ ℚ`
with basis multiplication `e_A * e_B = e_{A ∪ B}` if `Disjoint A B` and `0` otherwise:
1. Every `x` with `x ∅ = 0` has finite variable support `U` and satisfies `x ^ (U.card + 1) = 0`.
2. Every `x` with `x ∅ ≠ 0` is a unit (via the finite geometric series of `1 - (x ∅)⁻¹ * x`).
3. Consequently the only radical ideals of `SqFreeRing` are `ker(x ↦ x ∅)` and `⊤`, so
   `HasACCRadical SqFreeRing` holds immediately.
4. In `PowerSeries SqFreeRing`, the series `f m = ∑_j e_{(m, j)} X^j` generate radical ideals
   `I n = (span {f m | m < n}).radical`. For every `n`, the coordinate projection killing all
   variables `(m, j)` with `m ≠ n` vanishes on `span {f m | m < n}` while fixing `f n`, and for
   every `k`, the coefficient of `X^(0 + 1 + ⋯ + (k - 1))` in `f n ^ k` has entry at
   `{(n, 0), …, (n, k - 1)}` at least `1`, so `f n ^ k ≠ 0`. Hence `f n ∈ I (n + 1) \ I n` for
   all `n`, contradicting `HasACCRadical (PowerSeries SqFreeRing)`.
-/

namespace OMA.Proof_mo_323581

private abbrev Var := ℕ × ℕ
private abbrev Basis := Finset Var

private noncomputable def mulFinsupp (x y : Basis →₀ ℚ) : Basis →₀ ℚ :=
  x.sum fun A a => y.sum fun B b => if Disjoint A B then Finsupp.single (A ∪ B) (a * b) else 0

private lemma mulFinsupp_zero_left (y : Basis →₀ ℚ) : mulFinsupp 0 y = 0 := by
  simp [mulFinsupp]

private lemma mulFinsupp_zero_right (x : Basis →₀ ℚ) : mulFinsupp x 0 = 0 := by
  simp [mulFinsupp]

private lemma mulFinsupp_add_left (x₁ x₂ y : Basis →₀ ℚ) :
    mulFinsupp (x₁ + x₂) y = mulFinsupp x₁ y + mulFinsupp x₂ y := by
  unfold mulFinsupp
  rw [Finsupp.sum_add_index']
  · intro A; simp
  · intro A a₁ a₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr (fun B _ => ?_)
    split_ifs
    · rw [add_mul, Finsupp.single_add]
    · simp

private lemma mulFinsupp_add_right (x y₁ y₂ : Basis →₀ ℚ) :
    mulFinsupp x (y₁ + y₂) = mulFinsupp x y₁ + mulFinsupp x y₂ := by
  unfold mulFinsupp
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr (fun A _ => ?_)
  rw [Finsupp.sum_add_index']
  · intro B; simp
  · intro B b₁ b₂
    split_ifs
    · rw [mul_add, Finsupp.single_add]
    · simp

private lemma mulFinsupp_single_single (A B : Basis) (a b : ℚ) :
    mulFinsupp (Finsupp.single A a) (Finsupp.single B b) =
      if Disjoint A B then Finsupp.single (A ∪ B) (a * b) else 0 := by
  unfold mulFinsupp
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by split_ifs <;> simp)]

private lemma mulFinsupp_assoc (x y z : Basis →₀ ℚ) :
    mulFinsupp (mulFinsupp x y) z = mulFinsupp x (mulFinsupp y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left]
  | add x₁ x₂ ih₁ ih₂ => simp only [mulFinsupp_add_left, ih₁, ih₂]
  | single A a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [mulFinsupp_zero_left, mulFinsupp_zero_right]
    | add y₁ y₂ ih₁ ih₂ => simp only [mulFinsupp_add_left, mulFinsupp_add_right, ih₁, ih₂]
    | single B b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [mulFinsupp_zero_right]
      | add z₁ z₂ ih₁ ih₂ => simp only [mulFinsupp_add_right, ih₁, ih₂]
      | single C c =>
        simp only [mulFinsupp_single_single]
        by_cases hAB : Disjoint A B <;> by_cases hBC : Disjoint B C <;> by_cases hAC : Disjoint A C
        · have h1 : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
          have h2 : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
          simp only [hAB, hBC, ↓reduceIte, mulFinsupp_single_single, h1, h2, Finset.union_assoc,
            mul_assoc]
        · have h1 : ¬ Disjoint (A ∪ B) C := fun h => hAC (Finset.disjoint_union_left.mp h).1
          have h2 : ¬ Disjoint A (B ∪ C) := fun h => hAC (Finset.disjoint_union_right.mp h).2
          simp only [hAB, hBC, ↓reduceIte, mulFinsupp_single_single, h1, h2]
        · have h1 : ¬ Disjoint (A ∪ B) C := fun h => hBC (Finset.disjoint_union_left.mp h).2
          simp only [hAB, hBC, ↓reduceIte, mulFinsupp_single_single, mulFinsupp_zero_right, h1]
        · have h1 : ¬ Disjoint (A ∪ B) C := fun h => hBC (Finset.disjoint_union_left.mp h).2
          simp only [hAB, hBC, ↓reduceIte, mulFinsupp_single_single, mulFinsupp_zero_right, h1]
        · have h2 : ¬ Disjoint A (B ∪ C) := fun h => hAB (Finset.disjoint_union_right.mp h).1
          simp only [hAB, hBC, ↓reduceIte, mulFinsupp_single_single, mulFinsupp_zero_left, h2]
        · have h2 : ¬ Disjoint A (B ∪ C) := fun h => hAB (Finset.disjoint_union_right.mp h).1
          simp only [hAB, hBC, ↓reduceIte, mulFinsupp_single_single, mulFinsupp_zero_left, h2]
        · simp only [hAB, hBC, ↓reduceIte, mulFinsupp_zero_left, mulFinsupp_zero_right]
        · simp only [hAB, hBC, ↓reduceIte, mulFinsupp_zero_left, mulFinsupp_zero_right]

private lemma mulFinsupp_comm (x y : Basis →₀ ℚ) :
    mulFinsupp x y = mulFinsupp y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left, mulFinsupp_zero_right]
  | add x₁ x₂ ih₁ ih₂ => simp only [mulFinsupp_add_left, mulFinsupp_add_right, ih₁, ih₂]
  | single A a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [mulFinsupp_zero_left, mulFinsupp_zero_right]
    | add y₁ y₂ ih₁ ih₂ => simp only [mulFinsupp_add_left, mulFinsupp_add_right, ih₁, ih₂]
    | single B b =>
      simp only [mulFinsupp_single_single]
      by_cases hAB : Disjoint A B
      · simp only [hAB, hAB.symm, ↓reduceIte, Finset.union_comm, mul_comm]
      · have hBA : ¬ Disjoint B A := fun h => hAB h.symm
        simp only [hAB, hBA, ↓reduceIte]

private lemma mulFinsupp_one_left (x : Basis →₀ ℚ) :
    mulFinsupp (Finsupp.single ∅ 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_right]
  | add x₁ x₂ ih₁ ih₂ => simp only [mulFinsupp_add_right, ih₁, ih₂]
  | single A a =>
    rw [mulFinsupp_single_single]
    simp

private lemma mulFinsupp_one_right (x : Basis →₀ ℚ) :
    mulFinsupp x (Finsupp.single ∅ 1) = x := by
  rw [mulFinsupp_comm, mulFinsupp_one_left]

private lemma mulFinsupp_apply (x y : Basis →₀ ℚ) (S : Basis) :
    mulFinsupp x y S =
      x.sum fun A a => y.sum fun B b => if Disjoint A B ∧ A ∪ B = S then a * b else 0 := by
  unfold mulFinsupp
  simp only [Finsupp.sum_apply]
  refine Finsupp.sum_congr (fun A _ => ?_)
  refine Finsupp.sum_congr (fun B _ => ?_)
  by_cases hD : Disjoint A B
  · simp only [hD, ↓reduceIte, true_and, Finsupp.single_apply]
  · simp only [hD, ↓reduceIte, false_and, Finsupp.zero_apply]

private structure SqFreeRing : Type where
  toFun : Basis →₀ ℚ

private lemma SqFreeRing.ext {a b : SqFreeRing} (h : a.toFun = b.toFun) : a = b := by
  cases a; cases b; congr

private noncomputable instance : CommRing SqFreeRing where
  zero := ⟨0⟩
  one := ⟨Finsupp.single ∅ 1⟩
  add a b := ⟨a.toFun + b.toFun⟩
  neg a := ⟨-a.toFun⟩
  sub a b := ⟨a.toFun - b.toFun⟩
  mul a b := ⟨mulFinsupp a.toFun b.toFun⟩
  nsmul := fun n a => ⟨n • a.toFun⟩
  nsmul_zero _ := SqFreeRing.ext (zero_nsmul _)
  nsmul_succ _ _ := SqFreeRing.ext (succ_nsmul _ _)
  zsmul := fun n a => ⟨n • a.toFun⟩
  zsmul_zero' _ := SqFreeRing.ext (zero_zsmul _)
  zsmul_succ' n a := SqFreeRing.ext (by
    change ((n.succ : ℕ) : ℤ) • a.toFun = ((n : ℕ) : ℤ) • a.toFun + a.toFun
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := SqFreeRing.ext (by
    change Int.negSucc n • a.toFun = -(((n + 1 : ℕ) : ℤ) • a.toFun)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  add_assoc a b c := SqFreeRing.ext (add_assoc a.toFun b.toFun c.toFun)
  zero_add a := SqFreeRing.ext (zero_add a.toFun)
  add_zero a := SqFreeRing.ext (add_zero a.toFun)
  neg_add_cancel a := SqFreeRing.ext (neg_add_cancel a.toFun)
  add_comm a b := SqFreeRing.ext (add_comm a.toFun b.toFun)
  sub_eq_add_neg a b := SqFreeRing.ext (sub_eq_add_neg a.toFun b.toFun)
  mul_assoc a b c := SqFreeRing.ext (mulFinsupp_assoc a.toFun b.toFun c.toFun)
  one_mul a := SqFreeRing.ext (mulFinsupp_one_left a.toFun)
  mul_one a := SqFreeRing.ext (mulFinsupp_one_right a.toFun)
  left_distrib a b c := SqFreeRing.ext (mulFinsupp_add_right a.toFun b.toFun c.toFun)
  right_distrib a b c := SqFreeRing.ext (mulFinsupp_add_left a.toFun b.toFun c.toFun)
  zero_mul a := SqFreeRing.ext (mulFinsupp_zero_left a.toFun)
  mul_zero a := SqFreeRing.ext (mulFinsupp_zero_right a.toFun)
  mul_comm a b := SqFreeRing.ext (mulFinsupp_comm a.toFun b.toFun)

private lemma toFun_zero : (0 : SqFreeRing).toFun = 0 := rfl
private lemma toFun_one : (1 : SqFreeRing).toFun = Finsupp.single ∅ 1 := rfl
private lemma toFun_add (a b : SqFreeRing) : (a + b).toFun = a.toFun + b.toFun := rfl
private lemma toFun_sub (a b : SqFreeRing) : (a - b).toFun = a.toFun - b.toFun := rfl
private lemma toFun_mul (a b : SqFreeRing) : (a * b).toFun = mulFinsupp a.toFun b.toFun := rfl

private lemma toFun_mul_empty (a b : SqFreeRing) :
    (a * b).toFun ∅ = a.toFun ∅ * b.toFun ∅ := by
  rw [toFun_mul, mulFinsupp_apply]
  unfold Finsupp.sum
  have h1 : ∀ A ∈ a.toFun.support,
      (∑ B ∈ b.toFun.support, if Disjoint A B ∧ A ∪ B = ∅ then a.toFun A * b.toFun B else 0) =
      if A = ∅ then a.toFun ∅ * b.toFun ∅ else 0 := by
    intro A _
    by_cases hA : A = ∅
    · subst hA
      simp only [Finset.disjoint_empty_left, Finset.empty_union, true_and, ↓reduceIte]
      by_cases h0 : (∅ : Basis) ∈ b.toFun.support
      · rw [Finset.sum_eq_single_of_mem ∅ h0 (fun B _ hB => by simp [hB])]
        simp
      · rw [Finsupp.notMem_support_iff.mp h0, mul_zero]
        exact Finset.sum_eq_zero (fun B hB => by
          have hne : B ≠ ∅ := fun h => h0 (h ▸ hB)
          simp [hne])
    · simp only [hA, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro B _
      have hne : A ∪ B ≠ ∅ := fun h => hA (Finset.union_eq_empty.mp h).1
      simp [hne]
  rw [Finset.sum_congr rfl h1]
  by_cases h0 : (∅ : Basis) ∈ a.toFun.support
  · rw [Finset.sum_eq_single_of_mem ∅ h0 (fun A _ hA => by simp [hA])]
    simp
  · rw [Finsupp.notMem_support_iff.mp h0, zero_mul]
    exact Finset.sum_eq_zero (fun A hA => by
      have hne : A ≠ ∅ := fun h => h0 (h ▸ hA)
      simp [hne])

private noncomputable def evEmpty : SqFreeRing →+* ℚ where
  toFun x := x.toFun ∅
  map_one' := by simp [toFun_one]
  map_mul' := toFun_mul_empty
  map_zero' := by simp [toFun_zero]
  map_add' x y := by simp [toFun_add]

private lemma support_mul_mem {a b : SqFreeRing} {S : Basis} (hS : S ∈ (a * b).toFun.support) :
    ∃ A ∈ a.toFun.support, ∃ B ∈ b.toFun.support, Disjoint A B ∧ A ∪ B = S := by
  have hne : (a * b).toFun S ≠ 0 := Finsupp.mem_support_iff.mp hS
  rw [toFun_mul, mulFinsupp_apply] at hne
  by_contra hnone
  push Not at hnone
  apply hne
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro A hA
  apply Finset.sum_eq_zero
  intro B hB
  have hcond : ¬ (Disjoint A B ∧ A ∪ B = S) := fun ⟨h1, h2⟩ => hnone A hA B hB h1 h2
  simp [hcond]

private lemma nilpotent_of_evEmpty_zero (x : SqFreeRing) (hx : x.toFun ∅ = 0) :
    ∃ N : ℕ, x ^ N = 0 := by
  let U : Finset Var := x.toFun.support.biUnion id
  have hpow : ∀ k : ℕ, ∀ S ∈ (x ^ k).toFun.support, S ⊆ U ∧ k ≤ S.card := by
    intro k
    induction k with
    | zero =>
      intro S hS
      rw [pow_zero, toFun_one] at hS
      have hSe : S = ∅ := by
        by_contra hne
        have := Finsupp.mem_support_iff.mp hS
        simp [Ne.symm hne] at this
      subst hSe
      exact ⟨Finset.empty_subset U, le_rfl⟩
    | succ k ih =>
      intro S hS
      rw [pow_succ] at hS
      obtain ⟨A, hA, B, hB, hdisj, rfl⟩ := support_mul_mem hS
      obtain ⟨hAU, hAk⟩ := ih A hA
      have hBU : B ⊆ U := Finset.subset_biUnion_of_mem id hB
      have hBne : B ≠ ∅ := by
        intro hBe
        subst hBe
        exact Finsupp.mem_support_iff.mp hB hx
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBne)
      refine ⟨Finset.union_subset hAU hBU, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj]
      omega
  refine ⟨U.card + 1, SqFreeRing.ext ?_⟩
  ext S
  by_contra hne
  have hmem : S ∈ (x ^ (U.card + 1)).toFun.support := Finsupp.mem_support_iff.mpr hne
  obtain ⟨hSU, hcard⟩ := hpow (U.card + 1) S hmem
  have hle : S.card ≤ U.card := Finset.card_le_card hSU
  omega

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (v : R) (N : ℕ) :
    (1 - v) * ∑ i ∈ Finset.range N, v ^ i = 1 - v ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma isUnit_of_evEmpty_ne_zero (x : SqFreeRing) (hx : x.toFun ∅ ≠ 0) :
    IsUnit x := by
  let ci : SqFreeRing := ⟨Finsupp.single ∅ (x.toFun ∅)⁻¹⟩
  let v : SqFreeRing := 1 - ci * x
  have hv0 : v.toFun ∅ = 0 := by
    dsimp only [v]
    rw [toFun_sub, Finsupp.sub_apply, toFun_mul_empty, toFun_one]
    simp only [ci, Finsupp.single_eq_same]
    rw [inv_mul_cancel₀ hx, sub_self]
  obtain ⟨N, hN⟩ := nilpotent_of_evEmpty_zero v hv0
  have hcix : ci * x = 1 - v := by dsimp only [v]; ring
  have hmul : x * (ci * ∑ i ∈ Finset.range N, v ^ i) = 1 := by
    calc
      x * (ci * ∑ i ∈ Finset.range N, v ^ i) = (ci * x) * ∑ i ∈ Finset.range N, v ^ i := by ring
      _ = (1 - v) * ∑ i ∈ Finset.range N, v ^ i := by rw [hcix]
      _ = 1 - v ^ N := one_sub_mul_geom_sum v N
      _ = 1 := by rw [hN, sub_zero]
  exact isUnit_iff_exists_inv.mpr ⟨ci * ∑ i ∈ Finset.range N, v ^ i, hmul⟩

private lemma hasACCRadical_sqFreeRing : OMA.S_mo_323581.HasACCRadical SqFreeRing := by
  let mIdeal : Ideal SqFreeRing := RingHom.ker evEmpty
  have hrad_eq : ∀ J : Ideal SqFreeRing, J.IsRadical → J = mIdeal ∨ J = ⊤ := by
    intro J hJ
    by_cases hex : ∃ x ∈ J, x.toFun ∅ ≠ 0
    · right
      obtain ⟨x, hxJ, hx0⟩ := hex
      exact Ideal.eq_top_of_isUnit_mem J hxJ (isUnit_of_evEmpty_ne_zero x hx0)
    · left
      push Not at hex
      apply le_antisymm
      · intro x hxJ
        exact hex x hxJ
      · intro x hxm
        obtain ⟨N, hN⟩ := nilpotent_of_evEmpty_zero x hxm
        exact hJ ⟨N, hN.symm ▸ J.zero_mem⟩
  intro I hmono hrad
  by_cases htop : ∃ N : ℕ, I N = ⊤
  · obtain ⟨N, hN⟩ := htop
    refine ⟨N, fun n hn => by rw [hN]; exact le_antisymm le_top (hN ▸ hmono hn)⟩
  · push Not at htop
    refine ⟨0, fun n _ => ?_⟩
    have h0 : I 0 = mIdeal := (hrad_eq (I 0) (hrad 0)).resolve_right (htop 0)
    have hn : I n = mIdeal := (hrad_eq (I n) (hrad n)).resolve_right (htop n)
    rw [hn, h0]

-- Projection killing all basis sets containing a pair (m, j) with m ≠ n
private noncomputable def projFinsupp (n : ℕ) (x : Basis →₀ ℚ) : Basis →₀ ℚ :=
  x.sum fun A a => if ∀ p ∈ A, p.1 = n then Finsupp.single A a else 0

private lemma projFinsupp_zero (n : ℕ) : projFinsupp n 0 = 0 := by
  simp [projFinsupp]

private lemma projFinsupp_add (n : ℕ) (x y : Basis →₀ ℚ) :
    projFinsupp n (x + y) = projFinsupp n x + projFinsupp n y := by
  unfold projFinsupp
  rw [Finsupp.sum_add_index']
  · intro A; simp
  · intro A a₁ a₂; split_ifs <;> simp [Finsupp.single_add]

private lemma projFinsupp_single (n : ℕ) (A : Basis) (a : ℚ) :
    projFinsupp n (Finsupp.single A a) = if ∀ p ∈ A, p.1 = n then Finsupp.single A a else 0 := by
  unfold projFinsupp
  rw [Finsupp.sum_single_index (by split_ifs <;> simp)]

private lemma projFinsupp_mul (n : ℕ) (x y : Basis →₀ ℚ) :
    projFinsupp n (mulFinsupp x y) = mulFinsupp (projFinsupp n x) (projFinsupp n y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [mulFinsupp_zero_left, projFinsupp_zero]
  | add x₁ x₂ ih₁ ih₂ => simp only [mulFinsupp_add_left, projFinsupp_add, ih₁, ih₂]
  | single A a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [mulFinsupp_zero_right, projFinsupp_zero]
    | add y₁ y₂ ih₁ ih₂ => simp only [mulFinsupp_add_right, projFinsupp_add, ih₁, ih₂]
    | single B b =>
      simp only [mulFinsupp_single_single, projFinsupp_single]
      by_cases hA : ∀ p ∈ A, p.1 = n <;> by_cases hB : ∀ p ∈ B, p.1 = n <;> by_cases hD : Disjoint A B
      · have hAB : ∀ p ∈ A ∪ B, p.1 = n := fun p hp =>
          (Finset.mem_union.mp hp).elim (hA p) (hB p)
        rw [if_pos hD, if_pos hA, if_pos hB, projFinsupp_single, if_pos hAB,
          mulFinsupp_single_single, if_pos hD]
      · rw [if_neg hD, if_pos hA, if_pos hB, projFinsupp_zero, mulFinsupp_single_single, if_neg hD]
      · have hAB : ¬ ∀ p ∈ A ∪ B, p.1 = n := fun h => hB (fun p hp => h p (Finset.mem_union_right _ hp))
        rw [if_pos hD, if_pos hA, if_neg hB, projFinsupp_single, if_neg hAB, mulFinsupp_zero_right]
      · rw [if_neg hD, if_pos hA, if_neg hB, projFinsupp_zero, mulFinsupp_zero_right]
      · have hAB : ¬ ∀ p ∈ A ∪ B, p.1 = n := fun h => hA (fun p hp => h p (Finset.mem_union_left _ hp))
        rw [if_pos hD, if_neg hA, if_pos hB, projFinsupp_single, if_neg hAB, mulFinsupp_zero_left]
      · rw [if_neg hD, if_neg hA, if_pos hB, projFinsupp_zero, mulFinsupp_zero_left]
      · have hAB : ¬ ∀ p ∈ A ∪ B, p.1 = n := fun h => hA (fun p hp => h p (Finset.mem_union_left _ hp))
        rw [if_pos hD, if_neg hA, if_neg hB, projFinsupp_single, if_neg hAB, mulFinsupp_zero_left]
      · rw [if_neg hD, if_neg hA, if_neg hB, projFinsupp_zero, mulFinsupp_zero_left]

private noncomputable def projRingHom (n : ℕ) : SqFreeRing →+* SqFreeRing where
  toFun x := ⟨projFinsupp n x.toFun⟩
  map_one' := SqFreeRing.ext (by rw [toFun_one, projFinsupp_single]; simp)
  map_mul' x y := SqFreeRing.ext (by rw [toFun_mul, toFun_mul]; exact projFinsupp_mul n x.toFun y.toFun)
  map_zero' := SqFreeRing.ext (by rw [toFun_zero]; exact projFinsupp_zero n)
  map_add' x y := SqFreeRing.ext (by rw [toFun_add, toFun_add]; exact projFinsupp_add n x.toFun y.toFun)

private noncomputable def series (m : ℕ) : PowerSeries SqFreeRing :=
  PowerSeries.mk fun j => ⟨Finsupp.single {(m, j)} 1⟩

private lemma map_proj_series_eq (n : ℕ) :
    PowerSeries.map (projRingHom n) (series n) = series n := by
  ext j
  rw [PowerSeries.coeff_map, series, PowerSeries.coeff_mk]
  apply SqFreeRing.ext
  change projFinsupp n (Finsupp.single {(n, j)} 1) = Finsupp.single {(n, j)} 1
  rw [projFinsupp_single]
  simp

private lemma map_proj_series_ne {n m : ℕ} (hne : m ≠ n) :
    PowerSeries.map (projRingHom n) (series m) = 0 := by
  ext j
  rw [PowerSeries.coeff_map, series, PowerSeries.coeff_mk, map_zero]
  apply SqFreeRing.ext
  rw [toFun_zero]
  change projFinsupp n (Finsupp.single {(m, j)} 1) = 0
  rw [projFinsupp_single]
  simp [hne]

private lemma mul_nonneg_toFun {a b : SqFreeRing}
    (ha : ∀ S, 0 ≤ a.toFun S) (hb : ∀ S, 0 ≤ b.toFun S) (S : Basis) :
    0 ≤ (a * b).toFun S := by
  rw [toFun_mul, mulFinsupp_apply]
  unfold Finsupp.sum
  apply Finset.sum_nonneg
  intro A _
  apply Finset.sum_nonneg
  intro B _
  dsimp only
  split_ifs
  · exact mul_nonneg (ha A) (hb B)
  · exact le_rfl

private lemma sum_toFun_apply {ι : Type*} (s : Finset ι) (g : ι → SqFreeRing) (S : Basis) :
    (∑ i ∈ s, g i).toFun S = ∑ i ∈ s, (g i).toFun S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, toFun_add, Finsupp.add_apply, ih]

private lemma series_pow_nonneg (n k d : ℕ) (S : Basis) :
    0 ≤ (PowerSeries.coeff d (series n ^ k)).toFun S := by
  induction k generalizing d S with
  | zero =>
    rw [pow_zero]
    by_cases hd : d = 0
    · subst hd
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_one, toFun_one, Finsupp.single_apply]
      split_ifs <;> norm_num
    · simp [PowerSeries.coeff_one, hd, toFun_zero]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, sum_toFun_apply]
    apply Finset.sum_nonneg
    intro pq _
    refine mul_nonneg_toFun (fun A => ih pq.1 A) (fun B => ?_) S
    rw [series, PowerSeries.coeff_mk, Finsupp.single_apply]
    split_ifs <;> norm_num

private def tri (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, i
private def blockSet (n k : ℕ) : Basis := (Finset.range k).image (fun i => (n, i))

private lemma series_pow_coeff_ge_one (n k : ℕ) :
    1 ≤ (PowerSeries.coeff (tri k) (series n ^ k)).toFun (blockSet n k) := by
  induction k with
  | zero =>
    rw [pow_zero, tri, Finset.range_zero, Finset.sum_empty, blockSet, Finset.range_zero,
      Finset.image_empty, PowerSeries.coeff_zero_eq_constantCoeff, map_one, toFun_one]
    simp
  | succ k ih =>
    have htri : tri (k + 1) = tri k + k := by
      simp [tri, Finset.sum_range_succ]
    have hblk : blockSet n k ∪ {(n, k)} = blockSet n (k + 1) := by
      ext p
      simp only [blockSet, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨k, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i = k
        · subst hik; exact Or.inr rfl
        · exact Or.inl ⟨i, by omega, rfl⟩
    have hdisj : Disjoint (blockSet n k) {(n, k)} := by
      rw [Finset.disjoint_singleton_right]
      simp [blockSet]
    rw [htri, pow_succ, PowerSeries.coeff_mul, sum_toFun_apply]
    let g : ℕ × ℕ → ℚ := fun pq =>
      (PowerSeries.coeff pq.1 (series n ^ k) * PowerSeries.coeff pq.2 (series n)).toFun
        (blockSet n (k + 1))
    change 1 ≤ ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal (tri k + k), g pq
    have hterm : g (tri k, k) ≤ ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal (tri k + k), g pq := by
      refine Finset.single_le_sum (f := g) (fun pq _ => ?_)
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
      refine mul_nonneg_toFun (fun A => series_pow_nonneg n k pq.1 A) (fun B => ?_) _
      rw [series, PowerSeries.coeff_mk, Finsupp.single_apply]
      split_ifs <;> norm_num
    refine le_trans ?_ hterm
    dsimp only [g]
    have hcoeff_k : PowerSeries.coeff k (series n) = ⟨Finsupp.single {(n, k)} 1⟩ := by
      rw [series, PowerSeries.coeff_mk]
    rw [hcoeff_k, toFun_mul, mulFinsupp_apply]
    unfold Finsupp.sum
    dsimp only
    have hBk_pos : (PowerSeries.coeff (tri k) (series n ^ k)).toFun (blockSet n k) ≠ 0 := by linarith
    have hmemA : blockSet n k ∈ (PowerSeries.coeff (tri k) (series n ^ k)).toFun.support :=
      Finsupp.mem_support_iff.mpr hBk_pos
    have hsingle : (Finsupp.single ({(n, k)} : Basis) (1 : ℚ)).support = {{(n, k)}} :=
      Finsupp.support_single_ne_zero _ one_ne_zero
    have hinner : ∀ A ∈ (PowerSeries.coeff (tri k) (series n ^ k)).toFun.support,
        0 ≤ ∑ B ∈ (Finsupp.single ({(n, k)} : Basis) (1 : ℚ)).support,
          if Disjoint A B ∧ A ∪ B = blockSet n (k + 1) then
            (PowerSeries.coeff (tri k) (series n ^ k)).toFun A *
              Finsupp.single ({(n, k)} : Basis) (1 : ℚ) B
          else 0 := by
      intro A _
      apply Finset.sum_nonneg
      intro B _
      split_ifs
      · refine mul_nonneg (series_pow_nonneg n k (tri k) A) ?_
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      · exact le_rfl
    have hle1 := Finset.single_le_sum hinner hmemA
    have hterm_eq :
        (∑ B ∈ (Finsupp.single ({(n, k)} : Basis) (1 : ℚ)).support,
          if Disjoint (blockSet n k) B ∧ blockSet n k ∪ B = blockSet n (k + 1) then
            (PowerSeries.coeff (tri k) (series n ^ k)).toFun (blockSet n k) *
              Finsupp.single ({(n, k)} : Basis) (1 : ℚ) B
          else 0) =
        (PowerSeries.coeff (tri k) (series n ^ k)).toFun (blockSet n k) := by
      rw [hsingle, Finset.sum_singleton]
      simp only [hdisj, hblk, and_self, ↓reduceIte, Finsupp.single_eq_same, mul_one]
    rw [hterm_eq] at hle1
    exact ih.trans hle1

private lemma series_pow_ne_zero (n k : ℕ) : series n ^ k ≠ 0 := by
  intro h0
  have h1 := series_pow_coeff_ge_one n k
  rw [h0, map_zero, toFun_zero, Finsupp.zero_apply] at h1
  linarith

private lemma not_hasACCRadical_powerSeries :
    ¬ OMA.S_mo_323581.HasACCRadical (PowerSeries SqFreeRing) := by
  intro hacc
  let I : ℕ → Ideal (PowerSeries SqFreeRing) :=
    fun n => (Ideal.span { g : PowerSeries SqFreeRing | ∃ m < n, g = series m }).radical
  have hmono : Monotone I := by
    intro a b hab
    apply Ideal.radical_mono
    apply Ideal.span_mono
    rintro g ⟨m, hm, rfl⟩
    exact ⟨m, lt_of_lt_of_le hm hab, rfl⟩
  have hrad : ∀ n, (I n).IsRadical := fun n => Ideal.radical_isRadical _
  obtain ⟨N, hN⟩ := hacc I hmono hrad
  have heq : I (N + 1) = I N := hN (N + 1) (Nat.le_succ N)
  have hmem : series N ∈ I (N + 1) :=
    Ideal.le_radical (Ideal.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩)
  rw [heq] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hker : Ideal.span { g : PowerSeries SqFreeRing | ∃ m < N, g = series m } ≤
      RingHom.ker (PowerSeries.map (projRingHom N)) := by
    rw [Ideal.span_le]
    rintro g ⟨m, hm, rfl⟩
    exact RingHom.mem_ker.mpr (map_proj_series_ne (Nat.ne_of_lt hm))
  have hzero : PowerSeries.map (projRingHom N) (series N ^ k) = 0 :=
    RingHom.mem_ker.mp (hker hk)
  rw [map_pow, map_proj_series_eq N] at hzero
  exact series_pow_ne_zero N k hzero

end OMA.Proof_mo_323581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323581.main) := by
  intro hmain
  exact OMA.Proof_mo_323581.not_hasACCRadical_powerSeries
    (hmain OMA.Proof_mo_323581.SqFreeRing OMA.Proof_mo_323581.hasACCRadical_sqFreeRing)
