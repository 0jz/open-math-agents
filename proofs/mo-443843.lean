import OMAStatements.S_mo_443843

/-!
# Disproof of `mo-443843`

We disprove `OMA.S_mo_443843.main` using the semisimple Lie algebra `g = sl₂(ℂ) × sl₂(ℂ)`,
its maximal unipotent Lie subalgebra `n = ℂ·E₁ ⊕ ℂ·E₂`, and the 2-dimensional nilpotent
`n`-module `N = ℂ²` on which both `E₁` and `E₂` act as the nonzero nilpotent matrix `E₁₂`.

If `N` were an `n`-module direct summand of a `g`-module `(M, σ)` via `j : N → M` and `p : M → N`
with `p ∘ j = id`, then the compressed Cartan operator `H = p ∘ σ(H₁) ∘ j ∈ End(N)` would satisfy
both `[H, E₁₂] = 2·E₁₂` (from `[H₁, E₁] = 2·E₁`) and `[H, E₁₂] = 0` (from `[H₁, E₂] = 0`),
yielding `2·E₁₂ = 0`, contradiction.
-/

namespace OMA.Proof_mo_443843

open scoped OMA.S_mo_443843

private structure SL2 where
  h : ℂ
  e : ℂ
  f : ℂ

private lemma SL2.ext {a b : SL2} (hh : a.h = b.h) (he : a.e = b.e) (hf : a.f = b.f) : a = b := by
  cases a; cases b; congr

private instance : Zero SL2 := ⟨⟨0, 0, 0⟩⟩
private instance : Add SL2 := ⟨fun a b => ⟨a.h + b.h, a.e + b.e, a.f + b.f⟩⟩
private instance : Neg SL2 := ⟨fun a => ⟨-a.h, -a.e, -a.f⟩⟩
private instance : Sub SL2 := ⟨fun a b => ⟨a.h - b.h, a.e - b.e, a.f - b.f⟩⟩
private instance : SMul ℕ SL2 := ⟨fun n a => ⟨n • a.h, n • a.e, n • a.f⟩⟩
private instance : SMul ℤ SL2 := ⟨fun n a => ⟨n • a.h, n • a.e, n • a.f⟩⟩
private instance : SMul ℂ SL2 := ⟨fun c a => ⟨c * a.h, c * a.e, c * a.f⟩⟩

@[simp] private lemma SL2.zero_h : (0 : SL2).h = 0 := rfl
@[simp] private lemma SL2.zero_e : (0 : SL2).e = 0 := rfl
@[simp] private lemma SL2.zero_f : (0 : SL2).f = 0 := rfl
@[simp] private lemma SL2.neg_h (a : SL2) : (-a).h = -a.h := rfl
@[simp] private lemma SL2.neg_e (a : SL2) : (-a).e = -a.e := rfl
@[simp] private lemma SL2.neg_f (a : SL2) : (-a).f = -a.f := rfl
@[simp] private lemma SL2.smul_h (c : ℂ) (a : SL2) : (c • a).h = c * a.h := rfl
@[simp] private lemma SL2.smul_e (c : ℂ) (a : SL2) : (c • a).e = c * a.e := rfl
@[simp] private lemma SL2.smul_f (c : ℂ) (a : SL2) : (c • a).f = c * a.f := rfl

private instance : AddCommGroup SL2 where
  add_assoc a b c := SL2.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := SL2.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := SL2.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero a := SL2.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := SL2.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' a := SL2.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := SL2.ext
    (by change ((n.succ : ℕ) : ℤ) • a.h = _; rw [Nat.cast_succ, add_zsmul, one_zsmul]; rfl)
    (by change ((n.succ : ℕ) : ℤ) • a.e = _; rw [Nat.cast_succ, add_zsmul, one_zsmul]; rfl)
    (by change ((n.succ : ℕ) : ℤ) • a.f = _; rw [Nat.cast_succ, add_zsmul, one_zsmul]; rfl)
  zsmul_neg' n a := SL2.ext
    (by change Int.negSucc n • a.h = -(((n + 1 : ℕ) : ℤ) • a.h); rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
    (by change Int.negSucc n • a.e = -(((n + 1 : ℕ) : ℤ) • a.e); rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
    (by change Int.negSucc n • a.f = -(((n + 1 : ℕ) : ℤ) • a.f); rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel a := SL2.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := SL2.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := SL2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private instance : Module ℂ SL2 where
  one_smul _ := SL2.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := SL2.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := SL2.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := SL2.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := SL2.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := SL2.ext (zero_mul _) (zero_mul _) (zero_mul _)

private instance : Bracket SL2 SL2 :=
  ⟨fun a b => ⟨a.e * b.f - a.f * b.e, 2 * (a.h * b.e - a.e * b.h), 2 * (a.f * b.h - a.h * b.f)⟩⟩

private instance : LieRing SL2 where
  add_lie a b c := SL2.ext
    (by change (a.e + b.e) * c.f - (a.f + b.f) * c.e = (a.e * c.f - a.f * c.e) + (b.e * c.f - b.f * c.e); ring)
    (by change 2 * ((a.h + b.h) * c.e - (a.e + b.e) * c.h) = 2 * (a.h * c.e - a.e * c.h) + 2 * (b.h * c.e - b.e * c.h); ring)
    (by change 2 * ((a.f + b.f) * c.h - (a.h + b.h) * c.f) = 2 * (a.f * c.h - a.h * c.f) + 2 * (b.f * c.h - b.h * c.f); ring)
  lie_add a b c := SL2.ext
    (by change a.e * (b.f + c.f) - a.f * (b.e + c.e) = (a.e * b.f - a.f * b.e) + (a.e * c.f - a.f * c.e); ring)
    (by change 2 * (a.h * (b.e + c.e) - a.e * (b.h + c.h)) = 2 * (a.h * b.e - a.e * b.h) + 2 * (a.h * c.e - a.e * c.h); ring)
    (by change 2 * (a.f * (b.h + c.h) - a.h * (b.f + c.f)) = 2 * (a.f * b.h - a.h * b.f) + 2 * (a.f * c.h - a.h * c.f); ring)
  lie_self a := SL2.ext (by change a.e * a.f - a.f * a.e = 0; ring)
    (by change 2 * (a.h * a.e - a.e * a.h) = 0; ring)
    (by change 2 * (a.f * a.h - a.h * a.f) = 0; ring)
  leibniz_lie a b c := SL2.ext
    (by change a.e * (2 * (b.f * c.h - b.h * c.f)) - a.f * (2 * (b.h * c.e - b.e * c.h)) =
          (2 * (a.h * b.e - a.e * b.h)) * c.f - (2 * (a.f * b.h - a.h * b.f)) * c.e +
          (b.e * (2 * (a.f * c.h - a.h * c.f)) - b.f * (2 * (a.h * c.e - a.e * c.h))); ring)
    (by change 2 * (a.h * (2 * (b.h * c.e - b.e * c.h)) - a.e * (b.e * c.f - b.f * c.e)) =
          2 * ((a.e * b.f - a.f * b.e) * c.e - (2 * (a.h * b.e - a.e * b.h)) * c.h) +
          2 * (b.h * (2 * (a.h * c.e - a.e * c.h)) - b.e * (a.e * c.f - a.f * c.e)); ring)
    (by change 2 * (a.f * (b.e * c.f - b.f * c.e) - a.h * (2 * (b.f * c.h - b.h * c.f))) =
          2 * ((2 * (a.f * b.h - a.h * b.f)) * c.h - (a.e * b.f - a.f * b.e) * c.f) +
          2 * (b.f * (a.e * c.f - a.f * c.e) - b.h * (2 * (a.f * c.h - a.h * c.f))); ring)

private instance : LieAlgebra ℂ SL2 where
  lie_smul c a b := SL2.ext
    (by change a.e * (c * b.f) - a.f * (c * b.e) = c * (a.e * b.f - a.f * b.e); ring)
    (by change 2 * (a.h * (c * b.e) - a.e * (c * b.h)) = c * (2 * (a.h * b.e - a.e * b.h)); ring)
    (by change 2 * (a.f * (c * b.h) - a.h * (c * b.f)) = c * (2 * (a.f * b.h - a.h * b.f)); ring)

private def sl2Equiv : SL2 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun a := ![a.h, a.e, a.f]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' c a := by ext i; fin_cases i <;> rfl

private instance : FiniteDimensional ℂ SL2 :=
  Module.Finite.equiv sl2Equiv.symm

private abbrev G := SL2 × SL2

private def H1 : G := (⟨1, 0, 0⟩, 0)
private def E1 : G := (⟨0, 1, 0⟩, 0)
private def F1 : G := (⟨0, 0, 1⟩, 0)
private def H2 : G := (0, ⟨1, 0, 0⟩)
private def E2 : G := (0, ⟨0, 1, 0⟩)
private def F2 : G := (0, ⟨0, 0, 1⟩)

private lemma G_radical_eq_bot : LieAlgebra.radical ℂ G = ⊥ := by
  rw [LieAlgebra.radical, sSup_eq_bot]
  intro I hI
  have : LieAlgebra.IsSolvable I := hI
  rw [← LieAlgebra.abelian_of_solvable_ideal_eq_bot_iff I]
  set J := LieAlgebra.derivedAbelianOfIdeal I
  have hJab : IsLieAbelian J := LieAlgebra.abelian_derivedAbelianOfIdeal I
  have hcomm : ∀ x ∈ J, ∀ y ∈ J, ⁅x, y⁆ = 0 := fun x hx y hy => by
    change (⁅(⟨x, hx⟩ : J), (⟨y, hy⟩ : J)⁆ : J).1 = 0
    rw [trivial_lie_zero]
    rfl
  have hkill1 : ∀ c : ℂ, ((⟨c, 0, 0⟩, 0) : G) ∈ J → c = 0 := by
    intro c hc
    have h1 : ⁅E1, ((⟨c, 0, 0⟩, 0) : G)⁆ ∈ J := J.lie_mem hc
    have h2 : ⁅F1, ((⟨c, 0, 0⟩, 0) : G)⁆ ∈ J := J.lie_mem hc
    have h0 := hcomm _ h1 _ h2
    have hh : (⁅⁅E1, ((⟨c, 0, 0⟩, 0) : G)⁆, ⁅F1, ((⟨c, 0, 0⟩, 0) : G)⁆⁆ : G).1.h = 0 := by
      rw [h0]; rfl
    have hcalc : (⁅⁅E1, ((⟨c, 0, 0⟩, 0) : G)⁆, ⁅F1, ((⟨c, 0, 0⟩, 0) : G)⁆⁆ : G).1.h = -4 * c * c := by
      change (2 * (0 * 0 - 1 * c)) * (2 * (1 * c - 0 * 0)) -
        (2 * (0 * c - 0 * 0)) * (2 * (0 * 0 - 0 * c)) = -4 * c * c
      ring
    rw [hcalc] at hh
    have hsq : c * c = 0 := by
      have h4 : (-4 : ℂ) ≠ 0 := by norm_num
      have : -4 * (c * c) = 0 := by linear_combination hh
      exact (mul_eq_zero.mp this).resolve_left h4
    exact mul_self_eq_zero.mp hsq
  have hkill2 : ∀ c : ℂ, ((0, ⟨c, 0, 0⟩) : G) ∈ J → c = 0 := by
    intro c hc
    have h1 : ⁅E2, ((0, ⟨c, 0, 0⟩) : G)⁆ ∈ J := J.lie_mem hc
    have h2 : ⁅F2, ((0, ⟨c, 0, 0⟩) : G)⁆ ∈ J := J.lie_mem hc
    have h0 := hcomm _ h1 _ h2
    have hh : (⁅⁅E2, ((0, ⟨c, 0, 0⟩) : G)⁆, ⁅F2, ((0, ⟨c, 0, 0⟩) : G)⁆⁆ : G).2.h = 0 := by
      rw [h0]; rfl
    have hcalc : (⁅⁅E2, ((0, ⟨c, 0, 0⟩) : G)⁆, ⁅F2, ((0, ⟨c, 0, 0⟩) : G)⁆⁆ : G).2.h = -4 * c * c := by
      change (2 * (0 * 0 - 1 * c)) * (2 * (1 * c - 0 * 0)) -
        (2 * (0 * c - 0 * 0)) * (2 * (0 * 0 - 0 * c)) = -4 * c * c
      ring
    rw [hcalc] at hh
    have hsq : c * c = 0 := by
      have h4 : (-4 : ℂ) ≠ 0 := by norm_num
      have : -4 * (c * c) = 0 := by linear_combination hh
      exact (mul_eq_zero.mp this).resolve_left h4
    exact mul_self_eq_zero.mp hsq
  rw [eq_bot_iff]
  intro p hp
  rw [LieSubmodule.mem_bot]
  rcases p with ⟨⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩⟩
  have hh1 : h1 = 0 := by
    have hmem : ⁅F1, ⁅H1, ⁅E1, ((⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩) : G)⁆⁆⁆ ∈ J :=
      J.lie_mem (J.lie_mem (J.lie_mem hp))
    have heq : ⁅F1, ⁅H1, ⁅E1, ((⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩) : G)⁆⁆⁆ = ((⟨4 * h1, 0, 0⟩, 0) : G) := by
      apply Prod.ext
      · apply SL2.ext <;> (simp [H1, E1, F1, Bracket.bracket]; try ring)
      · apply SL2.ext <;> (simp [H1, E1, F1, Bracket.bracket]; try ring)
    rw [heq] at hmem
    have h4 := hkill1 (4 * h1) hmem
    have : (4 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h4).resolve_left this
  subst hh1
  have hf1 : f1 = 0 := by
    have hmem : ⁅E1, ((⟨0, e1, f1⟩, ⟨h2, e2, f2⟩) : G)⁆ ∈ J := J.lie_mem hp
    have heq : ⁅E1, ((⟨0, e1, f1⟩, ⟨h2, e2, f2⟩) : G)⁆ = ((⟨f1, 0, 0⟩, 0) : G) := by
      apply Prod.ext
      · apply SL2.ext <;> (simp [E1, Bracket.bracket]; try ring)
      · apply SL2.ext <;> (simp [E1, Bracket.bracket]; try ring)
    rw [heq] at hmem
    exact hkill1 f1 hmem
  have he1 : e1 = 0 := by
    have hmem : ⁅F1, ((⟨0, e1, f1⟩, ⟨h2, e2, f2⟩) : G)⁆ ∈ J := J.lie_mem hp
    have heq : ⁅F1, ((⟨0, e1, f1⟩, ⟨h2, e2, f2⟩) : G)⁆ = ((⟨-e1, 0, 0⟩, 0) : G) := by
      apply Prod.ext
      · apply SL2.ext <;> (simp [F1, Bracket.bracket]; try ring)
      · apply SL2.ext <;> (simp [F1, Bracket.bracket]; try ring)
    rw [heq] at hmem
    have hneg := hkill1 (-e1) hmem
    exact neg_eq_zero.mp hneg
  have hh2 : h2 = 0 := by
    have hmem : ⁅F2, ⁅H2, ⁅E2, ((⟨0, e1, f1⟩, ⟨h2, e2, f2⟩) : G)⁆⁆⁆ ∈ J :=
      J.lie_mem (J.lie_mem (J.lie_mem hp))
    have heq : ⁅F2, ⁅H2, ⁅E2, ((⟨0, e1, f1⟩, ⟨h2, e2, f2⟩) : G)⁆⁆⁆ = ((0, ⟨4 * h2, 0, 0⟩) : G) := by
      apply Prod.ext
      · apply SL2.ext <;> (simp [H2, E2, F2, Bracket.bracket]; try ring)
      · apply SL2.ext <;> (simp [H2, E2, F2, Bracket.bracket]; try ring)
    rw [heq] at hmem
    have h4 := hkill2 (4 * h2) hmem
    have : (4 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h4).resolve_left this
  subst hh2
  have hf2 : f2 = 0 := by
    have hmem : ⁅E2, ((⟨0, e1, f1⟩, ⟨0, e2, f2⟩) : G)⁆ ∈ J := J.lie_mem hp
    have heq : ⁅E2, ((⟨0, e1, f1⟩, ⟨0, e2, f2⟩) : G)⁆ = ((0, ⟨f2, 0, 0⟩) : G) := by
      apply Prod.ext
      · apply SL2.ext <;> (simp [E2, Bracket.bracket]; try ring)
      · apply SL2.ext <;> (simp [E2, Bracket.bracket]; try ring)
    rw [heq] at hmem
    exact hkill2 f2 hmem
  have he2 : e2 = 0 := by
    have hmem : ⁅F2, ((⟨0, e1, f1⟩, ⟨0, e2, f2⟩) : G)⁆ ∈ J := J.lie_mem hp
    have heq : ⁅F2, ((⟨0, e1, f1⟩, ⟨0, e2, f2⟩) : G)⁆ = ((0, ⟨-e2, 0, 0⟩) : G) := by
      apply Prod.ext
      · apply SL2.ext <;> (simp [F2, Bracket.bracket]; try ring)
      · apply SL2.ext <;> (simp [F2, Bracket.bracket]; try ring)
    rw [heq] at hmem
    have hneg := hkill2 (-e2) hmem
    exact neg_eq_zero.mp hneg
  subst hf1; subst he1; subst hf2; subst he2
  rfl

private def nSub : LieSubalgebra ℂ G where
  carrier := {p : G | p.1.h = 0 ∧ p.1.f = 0 ∧ p.2.h = 0 ∧ p.2.f = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change a.1.h + b.1.h = 0; rw [ha.1, hb.1, add_zero]
    · change a.1.f + b.1.f = 0; rw [ha.2.1, hb.2.1, add_zero]
    · change a.2.h + b.2.h = 0; rw [ha.2.2.1, hb.2.2.1, add_zero]
    · change a.2.f + b.2.f = 0; rw [ha.2.2.2, hb.2.2.2, add_zero]
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change c * a.1.h = 0; rw [ha.1, mul_zero]
    · change c * a.1.f = 0; rw [ha.2.1, mul_zero]
    · change c * a.2.h = 0; rw [ha.2.2.1, mul_zero]
    · change c * a.2.f = 0; rw [ha.2.2.2, mul_zero]
  lie_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change a.1.e * b.1.f - a.1.f * b.1.e = 0; rw [ha.2.1, hb.2.1]; ring
    · change 2 * (a.1.f * b.1.h - a.1.h * b.1.f) = 0; rw [ha.1, ha.2.1]; ring
    · change a.2.e * b.2.f - a.2.f * b.2.e = 0; rw [ha.2.2.2, hb.2.2.2]; ring
    · change 2 * (a.2.f * b.2.h - a.2.h * b.2.f) = 0; rw [ha.2.2.1, ha.2.2.2]; ring

private lemma nilpotent_eigenvalue_zero {T : Module.End ℂ G} (hT : IsNilpotent T)
    {v : G} (hv : v ≠ 0) {c : ℂ} (heig : T v = c • v) : c = 0 := by
  obtain ⟨k, hk⟩ := hT
  have hpow : ∀ m : ℕ, (T ^ m) v = c ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, heig, smul_smul, pow_succ]
  have h0 : c ^ k • v = 0 := by
    rw [← hpow k, hk]
    rfl
  have hc : c ^ k = 0 := (smul_eq_zero.mp h0).resolve_right hv
  by_contra hne
  exact pow_ne_zero k hne hc

private lemma nSub_maximal_unipotent : Maximal OMA.S_mo_443843.Unipotent nSub := by
  constructor
  · intro x
    refine ⟨3, ?_⟩
    apply LinearMap.ext
    intro y
    simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply,
      LieModule.toEnd_apply_apply, LinearMap.zero_apply]
    rcases x with ⟨⟨⟨xh1, xe1, xf1⟩, ⟨xh2, xe2, xf2⟩⟩, hx1, hx2, hx3, hx4⟩
    dsimp at hx1 hx2 hx3 hx4
    subst hx1; subst hx2; subst hx3; subst hx4
    rcases y with ⟨⟨yh1, ye1, yf1⟩, ⟨yh2, ye2, yf2⟩⟩
    apply Prod.ext
    · apply SL2.ext <;> (change _ = 0; simp [Bracket.bracket])
    · apply SL2.ext <;> (change _ = 0; simp [Bracket.bracket])
  · intro m hm hle p hp
    rcases p with ⟨⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩⟩
    have hE1_m : E1 ∈ m := hle ⟨rfl, rfl, rfl, rfl⟩
    have hE2_m : E2 ∈ m := hle ⟨rfl, rfl, rfl, rfl⟩
    have hE1_ne : E1 ≠ 0 := by
      intro h0
      have : (1 : ℂ) = 0 := congrArg (fun x : G => x.1.e) h0
      norm_num at this
    have hE2_ne : E2 ≠ 0 := by
      intro h0
      have : (1 : ℂ) = 0 := congrArg (fun x : G => x.2.e) h0
      norm_num at this
    have hf1 : f1 = 0 := by
      have hq : ⁅((⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩) : G), E1⁆ ∈ m := m.lie_mem hp hE1_m
      have heig : LieModule.toEnd ℂ G G ⁅((⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩) : G), E1⁆ E1 =
          (-2 * f1) • E1 := by
        apply Prod.ext
        · apply SL2.ext <;> (simp [E1, Bracket.bracket]; try ring)
        · apply SL2.ext <;> (simp [E1, Bracket.bracket]; try ring)
      have hc := nilpotent_eigenvalue_zero (hm ⟨_, hq⟩) hE1_ne heig
      have : (-2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hc).resolve_left this
    have hh1 : h1 = 0 := by
      have heig : LieModule.toEnd ℂ G G ((⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩) : G) E1 =
          (2 * h1) • E1 := by
        apply Prod.ext
        · apply SL2.ext <;> (simp [E1, Bracket.bracket, hf1]; try ring)
        · apply SL2.ext <;> (simp [E1, Bracket.bracket, hf1]; try ring)
      have hc := nilpotent_eigenvalue_zero (hm ⟨_, hp⟩) hE1_ne heig
      have : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hc).resolve_left this
    have hf2 : f2 = 0 := by
      have hq : ⁅((⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩) : G), E2⁆ ∈ m := m.lie_mem hp hE2_m
      have heig : LieModule.toEnd ℂ G G ⁅((⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩) : G), E2⁆ E2 =
          (-2 * f2) • E2 := by
        apply Prod.ext
        · apply SL2.ext <;> (simp [E2, Bracket.bracket]; try ring)
        · apply SL2.ext <;> (simp [E2, Bracket.bracket]; try ring)
      have hc := nilpotent_eigenvalue_zero (hm ⟨_, hq⟩) hE2_ne heig
      have : (-2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hc).resolve_left this
    have hh2 : h2 = 0 := by
      have heig : LieModule.toEnd ℂ G G ((⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩) : G) E2 =
          (2 * h2) • E2 := by
        apply Prod.ext
        · apply SL2.ext <;> (simp [E2, Bracket.bracket, hf2]; try ring)
        · apply SL2.ext <;> (simp [E2, Bracket.bracket, hf2]; try ring)
      have hc := nilpotent_eigenvalue_zero (hm ⟨_, hp⟩) hE2_ne heig
      have : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hc).resolve_left this
    exact ⟨hh1, hf1, hh2, hf2⟩

private abbrev N := Fin 2 → ℂ

private def E12 : Module.End ℂ N where
  toFun v i := if i = 0 then v 1 else 0
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

private lemma E12_sq : E12 * E12 = 0 := by
  ext v i
  fin_cases i <;> simp [E12]

private def rho : nSub →ₗ⁅ℂ⁆ Module.End ℂ N where
  toFun x := (x.1.1.e + x.1.2.e) • E12
  map_add' x y := by
    rw [← add_smul]
    congr 1
    change (x.1.1.e + y.1.1.e) + (x.1.2.e + y.1.2.e) = (x.1.1.e + x.1.2.e) + (y.1.1.e + y.1.2.e)
    ring
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_smul]
    congr 1
    change c * x.1.1.e + c * x.1.2.e = c * (x.1.1.e + x.1.2.e)
    ring
  map_lie' {x y} := by
    have hxy : ⁅x, y⁆ = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · apply SL2.ext
        · change x.1.1.e * y.1.1.f - x.1.1.f * y.1.1.e = 0
          rw [x.2.2.1, y.2.2.1]; ring
        · change 2 * (x.1.1.h * y.1.1.e - x.1.1.e * y.1.1.h) = 0
          rw [x.2.1, y.2.1]; ring
        · change 2 * (x.1.1.f * y.1.1.h - x.1.1.h * y.1.1.f) = 0
          rw [x.2.1, x.2.2.1]; ring
      · apply SL2.ext
        · change x.1.2.e * y.1.2.f - x.1.2.f * y.1.2.e = 0
          rw [x.2.2.2.2, y.2.2.2.2]; ring
        · change 2 * (x.1.2.h * y.1.2.e - x.1.2.e * y.1.2.h) = 0
          rw [x.2.2.2.1, y.2.2.2.1]; ring
        · change 2 * (x.1.2.f * y.1.2.h - x.1.2.h * y.1.2.f) = 0
          rw [x.2.2.2.1, x.2.2.2.2]; ring
    rw [hxy, Ring.lie_def]
    change ((0 : ℂ) + (0 : ℂ)) • E12 =
      ((x.1.1.e + x.1.2.e) • E12) * ((y.1.1.e + y.1.2.e) • E12) -
      ((y.1.1.e + y.1.2.e) • E12) * ((x.1.1.e + x.1.2.e) • E12)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, E12_sq]
    simp

private lemma rho_nilp : ∀ x : nSub, IsNilpotent (rho x) := by
  intro x
  refine ⟨2, ?_⟩
  change ((x.1.1.e + x.1.2.e) • E12) ^ 2 = 0
  rw [pow_two, smul_mul_smul_comm, E12_sq, smul_zero]

end OMA.Proof_mo_443843

open scoped OMA.S_mo_443843 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) := by
  intro hmain
  obtain ⟨M, _, _, _, σ, j, p, hpj, hinter⟩ :=
    hmain OMA.Proof_mo_443843.G OMA.Proof_mo_443843.G_radical_eq_bot
      OMA.Proof_mo_443843.nSub OMA.Proof_mo_443843.nSub_maximal_unipotent
      OMA.Proof_mo_443843.N OMA.Proof_mo_443843.rho OMA.Proof_mo_443843.rho_nilp
  let e1 : OMA.Proof_mo_443843.nSub := ⟨OMA.Proof_mo_443843.E1, ⟨rfl, rfl, rfl, rfl⟩⟩
  let e2 : OMA.Proof_mo_443843.nSub := ⟨OMA.Proof_mo_443843.E2, ⟨rfl, rfl, rfl, rfl⟩⟩
  have hrho1 : OMA.Proof_mo_443843.rho e1 = OMA.Proof_mo_443843.E12 := by
    change ((1 : ℂ) + 0) • OMA.Proof_mo_443843.E12 = OMA.Proof_mo_443843.E12
    simp
  have hrho2 : OMA.Proof_mo_443843.rho e2 = OMA.Proof_mo_443843.E12 := by
    change ((0 : ℂ) + 1) • OMA.Proof_mo_443843.E12 = OMA.Proof_mo_443843.E12
    simp
  have hbr1 : ⁅OMA.Proof_mo_443843.H1, (e1 : OMA.Proof_mo_443843.G)⁆ =
      (2 : ℂ) • (e1 : OMA.Proof_mo_443843.G) := by
    apply Prod.ext
    · apply OMA.Proof_mo_443843.SL2.ext
      · change (0 : ℂ) * 0 - 0 * 1 = 2 * 0; ring
      · change (2 : ℂ) * (1 * 1 - 0 * 0) = 2 * 1; ring
      · change (2 : ℂ) * (0 * 0 - 1 * 0) = 2 * 0; ring
    · change ⁅(0 : OMA.Proof_mo_443843.SL2), (0 : OMA.Proof_mo_443843.SL2)⁆ =
        (2 : ℂ) • (0 : OMA.Proof_mo_443843.SL2)
      rw [lie_zero, smul_zero]
  have hbr2 : ⁅OMA.Proof_mo_443843.H1, (e2 : OMA.Proof_mo_443843.G)⁆ = 0 :=
    Prod.ext (lie_zero _) (zero_lie _)
  have hσ1 : (σ OMA.Proof_mo_443843.H1).comp (σ (e1 : OMA.Proof_mo_443843.G)) -
      (σ (e1 : OMA.Proof_mo_443843.G)).comp (σ OMA.Proof_mo_443843.H1) =
      (2 : ℂ) • σ (e1 : OMA.Proof_mo_443843.G) := by
    have h := σ.map_lie OMA.Proof_mo_443843.H1 (e1 : OMA.Proof_mo_443843.G)
    rw [hbr1, map_smul, Ring.lie_def] at h
    exact h.symm
  have hσ2 : (σ OMA.Proof_mo_443843.H1).comp (σ (e2 : OMA.Proof_mo_443843.G)) -
      (σ (e2 : OMA.Proof_mo_443843.G)).comp (σ OMA.Proof_mo_443843.H1) = 0 := by
    have h := σ.map_lie OMA.Proof_mo_443843.H1 (e2 : OMA.Proof_mo_443843.G)
    rw [hbr2, map_zero, Ring.lie_def] at h
    exact h.symm
  let H : Module.End ℂ OMA.Proof_mo_443843.N := p.comp ((σ OMA.Proof_mo_443843.H1).comp j)
  have hcomm1 : H.comp OMA.Proof_mo_443843.E12 - OMA.Proof_mo_443843.E12.comp H =
      (2 : ℂ) • OMA.Proof_mo_443843.E12 := by
    apply LinearMap.ext
    intro v
    have h1 := LinearMap.congr_fun hσ1 (j v)
    have h1p := congrArg p h1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_sub, map_smul] at h1p
    have hj1 := LinearMap.congr_fun (hinter e1).1 v
    have hp1a := LinearMap.congr_fun (hinter e1).2 (σ OMA.Proof_mo_443843.H1 (j v))
    have hpjE := LinearMap.congr_fun hpj (OMA.Proof_mo_443843.E12 v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hrho1] at hj1 hp1a hpjE
    rw [hj1, hp1a, hpjE] at h1p
    exact h1p
  have hcomm2 : H.comp OMA.Proof_mo_443843.E12 - OMA.Proof_mo_443843.E12.comp H = 0 := by
    apply LinearMap.ext
    intro v
    have h2 := LinearMap.congr_fun hσ2 (j v)
    have h2p := congrArg p h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      map_sub, map_zero] at h2p
    have hj2 := LinearMap.congr_fun (hinter e2).1 v
    have hp2 := LinearMap.congr_fun (hinter e2).2 (σ OMA.Proof_mo_443843.H1 (j v))
    simp only [LinearMap.comp_apply, hrho2] at hj2 hp2
    rw [hj2, hp2] at h2p
    exact h2p
  have h2zero : (2 : ℂ) • OMA.Proof_mo_443843.E12 = 0 := hcomm1.symm.trans hcomm2
  have heval := congrFun (LinearMap.congr_fun h2zero ![0, 1]) 0
  simp [OMA.Proof_mo_443843.E12] at heval
