import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Proof of Unconditional U^3 Generalized Von Neumann Inequality for 4-APs on `ZMod p`

Proves `H2` of `R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1.H2.R3`: for any prime `p ≥ 5` and any
4-AP-free subset `E ⊆ ZMod p` with density `α = |E| / p` and balanced function `f = 1_E - α`,
`(|E| - α^4 p^2)^8 ≤ 3^8 p^{12} ∑_{x, h₁, h₂, h₃} ∏_{ε ∈ {0,1}^3} f(x + ε·h)`.

Proof outline:
1. Absence of nontrivial 4-APs gives `Λ(1_E, 1_E, 1_E, 1_E) = |E|`.
2. Telescoping `1_E = f + α` leaves two nonzero 4-AP forms (the other two vanish since `∑ f = 0`),
   both expressible as `T4 f A B C = ∑_{y, d} f(y) A(y+d) B(y+2d) C(y+3d)` with `|A|, |B|, |C| ≤ 1`.
3. Three applications of Cauchy-Schwarz eliminate `C`, `B`, `A` successively, yielding
   `(T4 f A B C)^8 ≤ p^{12} ∑_{k₁, k₂, k₃, y} Δ_{-k₃} Δ_{-2k₂} Δ_{-3k₁} f(y)`.
4. Since `p ≥ 5` is prime, `-1, -2, -3` are units in `ZMod p`, so rescaling identifies the sum with
   the unnormalized `U^3` norm `U_3(f)`. Combining the two terms gives `2^8 ≤ 3^8`.
-/

namespace OMA.VN4Proof1

open scoped BigOperators

private def delta {p : ℕ} (r : ZMod p) (F : ZMod p → ℝ) : ZMod p → ℝ :=
  fun z => F z * F (z + r)

private lemma delta_abs_le_one {p : ℕ} (r : ZMod p) (F : ZMod p → ℝ)
    (hF : ∀ z, |F z| ≤ 1) (z : ZMod p) : |delta r F z| ≤ 1 := by
  unfold delta
  rw [abs_mul]
  have h1 := hF z
  have h2 := hF (z + r)
  have h0 : 0 ≤ |F z| := abs_nonneg _
  nlinarith

private lemma sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  have h := abs_le.mp hx
  nlinarith

private def T4 {p : ℕ} [NeZero p] (f A B C : ZMod p → ℝ) : ℝ :=
  ∑ y : ZMod p, ∑ d : ZMod p, f y * A (y + d) * B (y + 2 * d) * C (y + 3 * d)

private lemma step1 {p : ℕ} [NeZero p] (f A B C : ZMod p → ℝ)
    (hC : ∀ z, |C z| ≤ 1) :
    (T4 f A B C) ^ 2 ≤
      (p : ℝ) * ∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        delta (-3 * k₁) f y * delta (-2 * k₁) A (y + d) * delta (-k₁) B (y + 2 * d) := by
  have hT : T4 f A B C =
      ∑ u : ZMod p, C u * (∑ d : ZMod p, f (u - 3 * d) * A (u - 2 * d) * B (u - d)) := by
    unfold T4
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        (∑ y : ZMod p, f y * A (y + d) * B (y + 2 * d) * C (y + 3 * d)) =
        ∑ u : ZMod p, C u * (f (u - 3 * d) * A (u - 2 * d) * B (u - d)) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (3 * d)) _ _ (fun y => ?_)
      change f y * A (y + d) * B (y + 2 * d) * C (y + 3 * d) =
        C (y + 3 * d) * (f (y + 3 * d - 3 * d) * A (y + 3 * d - 2 * d) * B (y + 3 * d - d))
      have e1 : y + 3 * d - 3 * d = y := by ring
      have e2 : y + 3 * d - 2 * d = y + d := by ring
      have e3 : y + 3 * d - d = y + 2 * d := by ring
      rw [e1, e2, e3]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
  have hcs : (T4 f A B C) ^ 2 ≤
      (∑ u : ZMod p, (C u) ^ 2) *
      (∑ u : ZMod p, (∑ d : ZMod p, f (u - 3 * d) * A (u - 2 * d) * B (u - d)) ^ 2) := by
    rw [hT]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hCsum : ∑ u : ZMod p, (C u) ^ 2 ≤ (p : ℝ) := by
    calc ∑ u : ZMod p, (C u) ^ 2
        ≤ ∑ _u : ZMod p, (1 : ℝ) := Finset.sum_le_sum (fun u _ => sq_le_one_of_abs_le_one (hC u))
      _ = (p : ℝ) := by simp [ZMod.card]
  have hSnn : 0 ≤ ∑ u : ZMod p, (∑ d : ZMod p, f (u - 3 * d) * A (u - 2 * d) * B (u - d)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbound : (T4 f A B C) ^ 2 ≤
      (p : ℝ) * ∑ u : ZMod p, (∑ d : ZMod p, f (u - 3 * d) * A (u - 2 * d) * B (u - d)) ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_right hCsum hSnn)
  have hexp :
      (∑ u : ZMod p, (∑ d : ZMod p, f (u - 3 * d) * A (u - 2 * d) * B (u - d)) ^ 2) =
      ∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        delta (-3 * k₁) f y * delta (-2 * k₁) A (y + d) * delta (-k₁) B (y + 2 * d) := by
    have h1 : (∑ u : ZMod p, (∑ d : ZMod p, f (u - 3 * d) * A (u - 2 * d) * B (u - d)) ^ 2) =
        ∑ u : ZMod p, ∑ d : ZMod p, ∑ d' : ZMod p,
          (f (u - 3 * d) * A (u - 2 * d) * B (u - d)) *
          (f (u - 3 * d') * A (u - 2 * d') * B (u - d')) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [sq, Finset.sum_mul_sum]
    rw [h1]
    have h2 : ∀ u d : ZMod p,
        (∑ d' : ZMod p,
          (f (u - 3 * d) * A (u - 2 * d) * B (u - d)) *
          (f (u - 3 * d') * A (u - 2 * d') * B (u - d'))) =
        ∑ k₁ : ZMod p,
          (f (u - 3 * d) * A (u - 2 * d) * B (u - d)) *
          (f (u - 3 * (d + k₁)) * A (u - 2 * (d + k₁)) * B (u - (d + k₁))) := by
      intro u d
      exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun k₁ => rfl)).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
    have h3 : ∀ d : ZMod p,
        (∑ u : ZMod p, ∑ k₁ : ZMod p,
          (f (u - 3 * d) * A (u - 2 * d) * B (u - d)) *
          (f (u - 3 * (d + k₁)) * A (u - 2 * (d + k₁)) * B (u - (d + k₁)))) =
        ∑ y : ZMod p, ∑ k₁ : ZMod p,
          delta (-3 * k₁) f y * delta (-2 * k₁) A (y + d) * delta (-k₁) B (y + 2 * d) := by
      intro d
      refine (Fintype.sum_equiv (Equiv.addRight (3 * d)) _ _ (fun y => ?_)).symm
      refine Finset.sum_congr rfl (fun k₁ _ => ?_)
      change delta (-3 * k₁) f y * delta (-2 * k₁) A (y + d) * delta (-k₁) B (y + 2 * d) =
        (f (y + 3 * d - 3 * d) * A (y + 3 * d - 2 * d) * B (y + 3 * d - d)) *
        (f (y + 3 * d - 3 * (d + k₁)) * A (y + 3 * d - 2 * (d + k₁)) * B (y + 3 * d - (d + k₁)))
      dsimp only [delta]
      have e1 : y + 3 * d - 3 * d = y := by ring
      have e2 : y + 3 * d - 2 * d = y + d := by ring
      have e3 : y + 3 * d - d = y + 2 * d := by ring
      have e4 : y + 3 * d - 3 * (d + k₁) = y + -3 * k₁ := by ring
      have e5 : y + 3 * d - 2 * (d + k₁) = y + d + -2 * k₁ := by ring
      have e6 : y + 3 * d - (d + k₁) = y + 2 * d + -k₁ := by ring
      rw [e1, e2, e3, e4, e5, e6]
      ring
    simp_rw [h3]
    rw [Finset.sum_comm]
    trans (∑ y : ZMod p, ∑ k₁ : ZMod p, ∑ d : ZMod p,
      delta (-3 * k₁) f y * delta (-2 * k₁) A (y + d) * delta (-k₁) B (y + 2 * d))
    · refine Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    · exact Finset.sum_comm
  rw [← hexp]
  exact hbound

private lemma step2 {p : ℕ} [NeZero p] (f₁ A₁ B₁ : ZMod p → ZMod p → ℝ)
    (hB₁ : ∀ k₁ z, |B₁ k₁ z| ≤ 1) :
    (∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d)) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        delta (-2 * k₂) (f₁ k₁) y * delta (-k₂) (A₁ k₁) (y + d) := by
  have hrew :
      (∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d)) =
      ∑ kv : ZMod p × ZMod p,
        B₁ kv.1 kv.2 * (∑ d : ZMod p, f₁ kv.1 (kv.2 - 2 * d) * A₁ kv.1 (kv.2 - d)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        (∑ y : ZMod p, f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d)) =
        ∑ v : ZMod p, B₁ k₁ v * (f₁ k₁ (v - 2 * d) * A₁ k₁ (v - d)) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (2 * d)) _ _ (fun y => ?_)
      change f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d) =
        B₁ k₁ (y + 2 * d) * (f₁ k₁ (y + 2 * d - 2 * d) * A₁ k₁ (y + 2 * d - d))
      have e1 : y + 2 * d - 2 * d = y := by ring
      have e2 : y + 2 * d - d = y + d := by ring
      rw [e1, e2]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
  have hcs :
      (∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d)) ^ 2 ≤
      (∑ kv : ZMod p × ZMod p, (B₁ kv.1 kv.2) ^ 2) *
      (∑ kv : ZMod p × ZMod p,
        (∑ d : ZMod p, f₁ kv.1 (kv.2 - 2 * d) * A₁ kv.1 (kv.2 - d)) ^ 2) := by
    rw [hrew]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hBsum : ∑ kv : ZMod p × ZMod p, (B₁ kv.1 kv.2) ^ 2 ≤ (p : ℝ) ^ 2 := by
    calc ∑ kv : ZMod p × ZMod p, (B₁ kv.1 kv.2) ^ 2
        ≤ ∑ _kv : ZMod p × ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum (fun kv _ => sq_le_one_of_abs_le_one (hB₁ kv.1 kv.2))
      _ = (p : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast
          ring
  have hSnn : 0 ≤ ∑ kv : ZMod p × ZMod p,
      (∑ d : ZMod p, f₁ kv.1 (kv.2 - 2 * d) * A₁ kv.1 (kv.2 - d)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbound := le_trans hcs (mul_le_mul_of_nonneg_right hBsum hSnn)
  have hexp :
      (∑ kv : ZMod p × ZMod p,
        (∑ d : ZMod p, f₁ kv.1 (kv.2 - 2 * d) * A₁ kv.1 (kv.2 - d)) ^ 2) =
      ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        delta (-2 * k₂) (f₁ k₁) y * delta (-k₂) (A₁ k₁) (y + d) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    have h1 :
        (∑ v : ZMod p, (∑ d : ZMod p, f₁ k₁ (v - 2 * d) * A₁ k₁ (v - d)) ^ 2) =
        ∑ v : ZMod p, ∑ d : ZMod p, ∑ d' : ZMod p,
          (f₁ k₁ (v - 2 * d) * A₁ k₁ (v - d)) * (f₁ k₁ (v - 2 * d') * A₁ k₁ (v - d')) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [sq, Finset.sum_mul_sum]
    rw [h1]
    have h2 : ∀ v d : ZMod p,
        (∑ d' : ZMod p,
          (f₁ k₁ (v - 2 * d) * A₁ k₁ (v - d)) * (f₁ k₁ (v - 2 * d') * A₁ k₁ (v - d'))) =
        ∑ k₂ : ZMod p,
          (f₁ k₁ (v - 2 * d) * A₁ k₁ (v - d)) *
          (f₁ k₁ (v - 2 * (d + k₂)) * A₁ k₁ (v - (d + k₂))) := by
      intro v d
      exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun k₂ => rfl)).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
    have h3 : ∀ d : ZMod p,
        (∑ v : ZMod p, ∑ k₂ : ZMod p,
          (f₁ k₁ (v - 2 * d) * A₁ k₁ (v - d)) *
          (f₁ k₁ (v - 2 * (d + k₂)) * A₁ k₁ (v - (d + k₂)))) =
        ∑ y : ZMod p, ∑ k₂ : ZMod p,
          delta (-2 * k₂) (f₁ k₁) y * delta (-k₂) (A₁ k₁) (y + d) := by
      intro d
      refine (Fintype.sum_equiv (Equiv.addRight (2 * d)) _ _ (fun y => ?_)).symm
      refine Finset.sum_congr rfl (fun k₂ _ => ?_)
      change delta (-2 * k₂) (f₁ k₁) y * delta (-k₂) (A₁ k₁) (y + d) =
        (f₁ k₁ (y + 2 * d - 2 * d) * A₁ k₁ (y + 2 * d - d)) *
        (f₁ k₁ (y + 2 * d - 2 * (d + k₂)) * A₁ k₁ (y + 2 * d - (d + k₂)))
      dsimp only [delta]
      have e1 : y + 2 * d - 2 * d = y := by ring
      have e2 : y + 2 * d - d = y + d := by ring
      have e3 : y + 2 * d - 2 * (d + k₂) = y + -2 * k₂ := by ring
      have e4 : y + 2 * d - (d + k₂) = y + d + -k₂ := by ring
      rw [e1, e2, e3, e4]
      ring
    simp_rw [h3]
    rw [Finset.sum_comm]
    trans (∑ y : ZMod p, ∑ k₂ : ZMod p, ∑ d : ZMod p,
      delta (-2 * k₂) (f₁ k₁) y * delta (-k₂) (A₁ k₁) (y + d))
    · refine Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    · exact Finset.sum_comm
  rw [← hexp]
  exact hbound

private lemma step3 {p : ℕ} [NeZero p] (f₂ A₂ : ZMod p → ZMod p → ZMod p → ℝ)
    (hA₂ : ∀ k₁ k₂ z, |A₂ k₁ k₂ z| ≤ 1) :
    (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) ^ 2 ≤
      (p : ℝ) ^ 4 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
        delta (-k₃) (f₂ k₁ k₂) y := by
  have hrew :
      (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) =
      ∑ t : (ZMod p × ZMod p) × ZMod p,
        A₂ t.1.1 t.1.2 t.2 * (∑ d : ZMod p, f₂ t.1.1 t.1.2 (t.2 - d)) := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        (∑ y : ZMod p, f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) =
        ∑ w : ZMod p, A₂ k₁ k₂ w * f₂ k₁ k₂ (w - d) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight d) _ _ (fun y => ?_)
      change f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d) = A₂ k₁ k₂ (y + d) * f₂ k₁ k₂ (y + d - d)
      rw [add_sub_cancel_right]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.mul_sum]
  have hcs :
      (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) ^ 2 ≤
      (∑ t : (ZMod p × ZMod p) × ZMod p, (A₂ t.1.1 t.1.2 t.2) ^ 2) *
      (∑ t : (ZMod p × ZMod p) × ZMod p,
        (∑ d : ZMod p, f₂ t.1.1 t.1.2 (t.2 - d)) ^ 2) := by
    rw [hrew]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hAsum : ∑ t : (ZMod p × ZMod p) × ZMod p, (A₂ t.1.1 t.1.2 t.2) ^ 2 ≤ (p : ℝ) ^ 3 := by
    calc ∑ t : (ZMod p × ZMod p) × ZMod p, (A₂ t.1.1 t.1.2 t.2) ^ 2
        ≤ ∑ _t : (ZMod p × ZMod p) × ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum (fun t _ => sq_le_one_of_abs_le_one (hA₂ t.1.1 t.1.2 t.2))
      _ = (p : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            ZMod.card, nsmul_eq_mul]
          push_cast
          ring
  have hSnn : 0 ≤ ∑ t : (ZMod p × ZMod p) × ZMod p,
      (∑ d : ZMod p, f₂ t.1.1 t.1.2 (t.2 - d)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbound := le_trans hcs (mul_le_mul_of_nonneg_right hAsum hSnn)
  have hexp :
      (∑ t : (ZMod p × ZMod p) × ZMod p,
        (∑ d : ZMod p, f₂ t.1.1 t.1.2 (t.2 - d)) ^ 2) =
      (p : ℝ) * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
        delta (-k₃) (f₂ k₁ k₂) y := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    have h1 :
        (∑ w : ZMod p, (∑ d : ZMod p, f₂ k₁ k₂ (w - d)) ^ 2) =
        ∑ w : ZMod p, ∑ d : ZMod p, ∑ d' : ZMod p,
          f₂ k₁ k₂ (w - d) * f₂ k₁ k₂ (w - d') := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [sq, Finset.sum_mul_sum]
    rw [h1]
    have h2 : ∀ w d : ZMod p,
        (∑ d' : ZMod p, f₂ k₁ k₂ (w - d) * f₂ k₁ k₂ (w - d')) =
        ∑ k₃ : ZMod p, f₂ k₁ k₂ (w - d) * f₂ k₁ k₂ (w - (d + k₃)) := by
      intro w d
      exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun k₃ => rfl)).symm
    simp_rw [h2]
    rw [Finset.sum_comm]
    have h3 : ∀ d : ZMod p,
        (∑ w : ZMod p, ∑ k₃ : ZMod p, f₂ k₁ k₂ (w - d) * f₂ k₁ k₂ (w - (d + k₃))) =
        ∑ y : ZMod p, ∑ k₃ : ZMod p, delta (-k₃) (f₂ k₁ k₂) y := by
      intro d
      refine (Fintype.sum_equiv (Equiv.addRight d) _ _ (fun y => ?_)).symm
      refine Finset.sum_congr rfl (fun k₃ _ => ?_)
      change delta (-k₃) (f₂ k₁ k₂) y = f₂ k₁ k₂ (y + d - d) * f₂ k₁ k₂ (y + d - (d + k₃))
      dsimp only [delta]
      have e1 : y + d - d = y := by ring
      have e2 : y + d - (d + k₃) = y + -k₃ := by ring
      rw [e1, e2]
    simp_rw [h3]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_comm]
  rw [hexp] at hbound
  calc (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
          f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) ^ 2
      ≤ (p : ℝ) ^ 3 * ((p : ℝ) * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
          delta (-k₃) (f₂ k₁ k₂) y) := hbound
    _ = (p : ℝ) ^ 4 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
          delta (-k₃) (f₂ k₁ k₂) y := by ring

private lemma T4_pow_eight_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (f A B C : ZMod p → ℝ)
    (hA : ∀ z, |A z| ≤ 1) (hB : ∀ z, |B z| ≤ 1) (hC : ∀ z, |C z| ≤ 1) :
    (T4 f A B C) ^ 8 ≤
      (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have hprime : p.Prime := Fact.out
  have : NeZero p := ⟨hprime.ne_zero⟩
  let f₁ : ZMod p → ZMod p → ℝ := fun k₁ => delta (-3 * k₁) f
  let A₁ : ZMod p → ZMod p → ℝ := fun k₁ => delta (-2 * k₁) A
  let B₁ : ZMod p → ZMod p → ℝ := fun k₁ => delta (-k₁) B
  let f₂ : ZMod p → ZMod p → ZMod p → ℝ := fun k₁ k₂ => delta (-2 * k₂) (f₁ k₁)
  let A₂ : ZMod p → ZMod p → ZMod p → ℝ := fun k₁ k₂ => delta (-k₂) (A₁ k₁)
  have hA₁ : ∀ k₁ z, |A₁ k₁ z| ≤ 1 := fun k₁ => delta_abs_le_one (-2 * k₁) A hA
  have hB₁ : ∀ k₁ z, |B₁ k₁ z| ≤ 1 := fun k₁ => delta_abs_le_one (-k₁) B hB
  have hA₂ : ∀ k₁ k₂ z, |A₂ k₁ k₂ z| ≤ 1 := fun k₁ k₂ => delta_abs_le_one (-k₂) (A₁ k₁) (hA₁ k₁)
  have h1 := step1 f A B C hC
  have h2 := step2 f₁ A₁ B₁ hB₁
  have h3 := step3 f₂ A₂ hA₂
  have h4 : (T4 f A B C) ^ 4 ≤
      (p : ℝ) ^ 4 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
        f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d) := by
    have hsq : ((T4 f A B C) ^ 2) ^ 2 ≤
        ((p : ℝ) * ∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
          f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    calc (T4 f A B C) ^ 4
        = ((T4 f A B C) ^ 2) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * (∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
            f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d)) ^ 2 := by
            linarith [show ((p : ℝ) * ∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
              f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d)) ^ 2 =
              (p : ℝ) ^ 2 * (∑ k₁ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
                f₁ k₁ y * A₁ k₁ (y + d) * B₁ k₁ (y + 2 * d)) ^ 2 by ring]
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
            f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (p : ℝ) ^ 4 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
            f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d) := by ring
  have h8 : (T4 f A B C) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
        delta (-k₃) (f₂ k₁ k₂) y := by
    have hsq : ((T4 f A B C) ^ 4) ^ 2 ≤
        ((p : ℝ) ^ 4 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
          f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    calc (T4 f A B C) ^ 8
        = ((T4 f A B C) ^ 4) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 8 * (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
            f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) ^ 2 := by
            linarith [show ((p : ℝ) ^ 4 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
              f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) ^ 2 =
              (p : ℝ) ^ 8 * (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ y : ZMod p, ∑ d : ZMod p,
                f₂ k₁ k₂ y * A₂ k₁ k₂ (y + d)) ^ 2 by ring]
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
            delta (-k₃) (f₂ k₁ k₂) y) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (p : ℝ) ^ 12 * ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
            delta (-k₃) (f₂ k₁ k₂) y := by ring
  have hm3 : (-3 : ZMod p) ≠ 0 := by
    refine neg_ne_zero.mpr ?_
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by simpa using h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h'
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hm2 : (-2 : ZMod p) ≠ 0 := by
    refine neg_ne_zero.mpr ?_
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hm1 : (-1 : ZMod p) ≠ 0 := by
    refine neg_ne_zero.mpr ?_
    have : Fact (1 < p) := ⟨hprime.one_lt⟩
    exact one_ne_zero
  have hU3 :
      (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
        delta (-k₃) (f₂ k₁ k₂) y) =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    have hscale :
        (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ y : ZMod p,
          delta (-k₃) (f₂ k₁ k₂) y) =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (-3 : ZMod p) hm3) _ _ (fun k₁ => ?_)
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (-2 : ZMod p) hm2) _ _ (fun k₂ => ?_)
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (-1 : ZMod p) hm1) _ _ (fun k₃ => ?_)
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [Equiv.mulLeft₀_apply, f₂, f₁, delta]
      have s1 : (-1 : ZMod p) * k₃ = -k₃ := by ring
      rw [s1]
      have e1 : x + -2 * k₂ + -3 * k₁ = x + -3 * k₁ + -2 * k₂ := by ring
      have e2 : x + -k₃ + -3 * k₁ = x + -3 * k₁ + -k₃ := by ring
      have e3 : x + -k₃ + -2 * k₂ = x + -2 * k₂ + -k₃ := by ring
      have e4 : x + -k₃ + -2 * k₂ + -3 * k₁ = x + -3 * k₁ + -2 * k₂ + -k₃ := by ring
      rw [e4, e3, e2, e1]
      ring
    rw [hscale]
    trans (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃))
    · refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => Finset.sum_comm))
    trans (∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃))
    · refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_comm)
    exact Finset.sum_comm
  rw [← hU3]
  exact h8

theorem main_proof :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R3.H2 := by
  intro p hp hp5 E hfree
  have hprime : p.Prime := hp.out
  have : NeZero p := ⟨hprime.ne_zero⟩
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hppos
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let g : ZMod p → ℝ := fun x => if x ∈ E then 1 else 0
  let f : ZMod p → ℝ := fun x => g x - α
  have hg_abs : ∀ z : ZMod p, |g z| ≤ 1 := by
    intro z
    simp only [g]
    split_ifs <;> norm_num
  have hα_abs : ∀ _z : ZMod p, |α| ≤ 1 := by
    intro _
    have hle : (E.card : ℝ) ≤ (p : ℝ) := by
      have hcard : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
      rw [ZMod.card] at hcard
      exact_mod_cast hcard
    have h0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hppos.le
    have h1 : α ≤ 1 := (div_le_one hppos).mpr hle
    rw [abs_of_nonneg h0]
    exact h1
  have hsum_g : ∑ x : ZMod p, g x = (E.card : ℝ) := by
    simp [g]
  have hsum_f : ∑ x : ZMod p, f x = 0 := by
    simp only [f, Finset.sum_sub_distrib, hsum_g, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, α]
    rw [mul_div_cancel₀ _ hpne, sub_self]
  have hΛg :
      (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d)) =
      (E.card : ℝ) := by
    have hinner : ∀ x : ZMod p,
        (∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d)) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [g, mul_zero, add_zero]
        split_ifs <;> norm_num
      · intro d _ hd0
        by_contra hnz
        have h0 : x ∈ E := by by_contra hx; simp [g, hx] at hnz
        have h1 : x + d ∈ E := by by_contra hx; simp [g, hx] at hnz
        have h2 : x + 2 * d ∈ E := by by_contra hx; simp [g, hx] at hnz
        have h3 : x + 3 * d ∈ E := by by_contra hx; simp [g, hx] at hnz
        apply hfree
        refine ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    simp_rw [hinner]
    exact hsum_g
  have hΛα : (∑ _x : ZMod p, ∑ _d : ZMod p, α ^ 4) = α ^ 4 * (p : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hzero3 : (∑ x : ZMod p, ∑ d : ZMod p, g x * f (x + d) * α ^ 2) = 0 := by
    have hinner : ∀ x : ZMod p, (∑ d : ZMod p, g x * f (x + d) * α ^ 2) = 0 := by
      intro x
      have hpull : (∑ d : ZMod p, g x * f (x + d) * α ^ 2) =
          (g x * α ^ 2) * ∑ d : ZMod p, f (x + d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => by ring)
      rw [hpull]
      have hshift : (∑ d : ZMod p, f (x + d)) = ∑ y : ZMod p, f y :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      rw [hshift, hsum_f, mul_zero]
    simp [hinner]
  have hzero4 : (∑ x : ZMod p, ∑ _d : ZMod p, f x * α ^ 3) = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hpull : (∑ x : ZMod p, (p : ℝ) * (f x * α ^ 3)) =
        ((p : ℝ) * α ^ 3) * ∑ x : ZMod p, f x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hpull, hsum_f, mul_zero]
  have hterm1 :
      (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * f (x + 3 * d)) =
      T4 f g g g := by
    unfold T4
    rw [Finset.sum_comm]
    trans (∑ d : ZMod p, ∑ y : ZMod p, f y * g (y + d) * g (y + 2 * d) * g (y + 3 * d))
    · refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun e => ?_)
      refine Fintype.sum_equiv (Equiv.addRight (3 * e)) _ _ (fun x => ?_)
      change g x * g (x + e) * g (x + 2 * e) * f (x + 3 * e) =
        f (x + 3 * e) * g (x + 3 * e + -e) * g (x + 3 * e + 2 * -e) * g (x + 3 * e + 3 * -e)
      have e1 : x + 3 * e + -e = x + 2 * e := by ring
      have e2 : x + 3 * e + 2 * -e = x + e := by ring
      have e3 : x + 3 * e + 3 * -e = x := by ring
      rw [e1, e2, e3]
      ring
    · rw [Finset.sum_comm]
  have hterm2 :
      (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * f (x + 2 * d) * α) =
      T4 f g g (fun _ => α) := by
    unfold T4
    rw [Finset.sum_comm]
    trans (∑ d : ZMod p, ∑ y : ZMod p, f y * g (y + d) * g (y + 2 * d) * α)
    · refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun e => ?_)
      refine Fintype.sum_equiv (Equiv.addRight (2 * e)) _ _ (fun x => ?_)
      change g x * g (x + e) * f (x + 2 * e) * α =
        f (x + 2 * e) * g (x + 2 * e + -e) * g (x + 2 * e + 2 * -e) * α
      have e1 : x + 2 * e + -e = x + e := by ring
      have e2 : x + 2 * e + 2 * -e = x := by ring
      rw [e1, e2]
      ring
    · rw [Finset.sum_comm]
  have htele : (E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2 = T4 f g g g + T4 f g g (fun _ => α) := by
    rw [← hΛg, ← hΛα, ← hterm1, ← hterm2]
    have hpt : ∀ x d : ZMod p,
        g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) - α ^ 4 =
        g x * g (x + d) * g (x + 2 * d) * f (x + 3 * d) +
        g x * g (x + d) * f (x + 2 * d) * α +
        g x * f (x + d) * α ^ 2 +
        f x * α ^ 3 := by
      intro x d
      simp only [f]
      ring
    calc (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d)) -
          ∑ x : ZMod p, ∑ d : ZMod p, α ^ 4
        = ∑ x : ZMod p, ∑ d : ZMod p,
            (g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) - α ^ 4) := by
            simp only [Finset.sum_sub_distrib]
      _ = ∑ x : ZMod p, ∑ d : ZMod p,
            (g x * g (x + d) * g (x + 2 * d) * f (x + 3 * d) +
             g x * g (x + d) * f (x + 2 * d) * α +
             g x * f (x + d) * α ^ 2 +
             f x * α ^ 3) := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ => hpt x d))
      _ = (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * f (x + 3 * d)) +
          (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * f (x + 2 * d) * α) +
          (∑ x : ZMod p, ∑ d : ZMod p, g x * f (x + d) * α ^ 2) +
          (∑ x : ZMod p, ∑ d : ZMod p, f x * α ^ 3) := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * f (x + 3 * d)) +
          (∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * f (x + 2 * d) * α) := by
            rw [hzero3, hzero4, add_zero, add_zero]
  set U3 : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hu8 : (T4 f g g g) ^ 8 ≤ (p : ℝ) ^ 12 * U3 :=
    T4_pow_eight_le hp5 f g g g hg_abs hg_abs hg_abs
  have hv8 : (T4 f g g (fun _ => α)) ^ 8 ≤ (p : ℝ) ^ 12 * U3 :=
    T4_pow_eight_le hp5 f g g (fun _ => α) hg_abs hg_abs hα_abs
  set u : ℝ := T4 f g g g
  set v : ℝ := T4 f g g (fun _ => α)
  have hM : 0 ≤ (p : ℝ) ^ 12 * U3 := le_trans (by positivity) hu8
  have h2 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
  have h4 : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
    have hsq : ((u + v) ^ 2) ^ 2 ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h2 2
    nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
  have h8 : (u + v) ^ 8 ≤ 128 * (u ^ 8 + v ^ 8) := by
    have hsq : ((u + v) ^ 4) ^ 2 ≤ (8 * (u ^ 4 + v ^ 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg (u ^ 4 - v ^ 4)]
  change ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U3
  rw [htele]
  have hfinal : (u + v) ^ 8 ≤ (3 : ℝ) ^ 8 * ((p : ℝ) ^ 12 * U3) := by linarith
  linarith

end OMA.VN4Proof1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R3.H2 :=
  OMA.VN4Proof1.main_proof
