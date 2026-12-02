import OMAStatements.S_mo_414650
import Mathlib

namespace OMA.P414650

open OMA.S_mo_414650

def code3 (x : ℚ) : Fin 3 := if x = -1 then 0 else if x = 0 then 1 else 2

def code2 (x : ℚ) : Fin 2 := if x = 0 then 0 else 1

lemma code3_inj {x y : ℚ} (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (h : code3 x = code3 y) : x = y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | (revert h; norm_num [code3] <;> decide)

lemma code2_inj {x y : ℚ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : code2 x = code2 y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | rfl | (simp [code2] at h)

def S (n : ℕ) := {B : OrthogonalTernary (n + 1) // ∀ j, 0 ≤ B.val 0 j}

def enc (n : ℕ) (B : S n) : (Fin (n + 1) → Fin 2) × (Fin n → Fin (n + 1) → Fin 3) :=
  (fun j => code2 (B.val.val 0 j), fun i j => code3 (B.val.val i.succ j))

lemma enc_inj (n : ℕ) : Function.Injective (enc n) := by
  rintro ⟨⟨A, hA1, hA2, hA3⟩, hA0⟩ ⟨⟨B, hB1, hB2, hB3⟩, hB0⟩ h
  simp only [enc, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have : A = B := by
    ext i j
    induction i using Fin.cases with
    | zero =>
      have e := congrFun h1 j
      have ha : A 0 j = 0 ∨ A 0 j = 1 := by
        have := hA0 j; rcases hA1 0 j with h | h | h <;> simp_all <;> linarith
      have hb : B 0 j = 0 ∨ B 0 j = 1 := by
        have := hB0 j; rcases hB1 0 j with h | h | h <;> simp_all <;> linarith
      exact code2_inj ha hb e
    | succ i =>
      exact code3_inj (hA1 _ _) (hB1 _ _) (congrFun (congrFun h2 i) j)
  subst this
  rfl

lemma surj (n : ℕ) : Function.Surjective
    (fun B : S n => (Quot.mk (@SignedPermutation (n + 1)) B.val)) := by
  rintro ⟨A, hA⟩
  obtain ⟨hA1, hA2, hA3⟩ := hA
  let t : Fin (n + 1) → ℚ := fun j => if A 0 j < 0 then -1 else 1
  have ht : ∀ j, t j = 1 ∨ t j = -1 := by
    intro j; simp only [t]; split_ifs <;> simp
  have ht2 : ∀ j, t j * t j = 1 := by
    intro j; rcases ht j with h | h <;> rw [h] <;> norm_num
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := fun i j => A i j * t j
  have hBA : B = A * Matrix.diagonal t := by
    ext i j; simp [B, Matrix.mul_diagonal]
  have hB : (∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1) ∧
      B.det ≠ 0 ∧ ∀ i j, i ≠ j → ∑ k, B i k * B j k = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [B]
      rcases hA1 i j with h | h | h <;> rcases ht j with h' | h' <;> rw [h, h'] <;> norm_num
    · rw [hBA, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero hA2 ?_
      rw [Finset.prod_ne_zero_iff]
      intro j _
      rcases ht j with h | h <;> rw [h] <;> norm_num
    · intro i j hij
      have : ∀ k, B i k * B j k = A i k * A j k := by
        intro k
        simp only [B]
        have := ht2 k
        linear_combination (A i k * A j k) * this
      simp only [this]
      exact hA3 i j hij
  refine ⟨⟨⟨B, hB⟩, ?_⟩, ?_⟩
  · intro j
    simp only [B, t]
    split_ifs with h
    · linarith
    · simpa using le_of_not_gt h
  · apply Quot.sound
    refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 1, t, fun _ => Or.inl rfl, ht, ?_⟩
    intro i j
    simp only [B, one_mul, Equiv.refl_apply]
    rw [mul_assoc, ht2, mul_one]

end OMA.P414650

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  have : Finite (OMA.P414650.S n) := Finite.of_injective _ (OMA.P414650.enc_inj n)
  calc Nat.card (Quot (@OMA.S_mo_414650.SignedPermutation (n + 1)))
      ≤ Nat.card (OMA.P414650.S n) := Nat.card_le_card_of_surjective _ (OMA.P414650.surj n)
    _ ≤ Nat.card ((Fin (n + 1) → Fin 2) × (Fin n → Fin (n + 1) → Fin 3)) :=
        Nat.card_le_card_of_injective _ (OMA.P414650.enc_inj n)
    _ = 2 ^ (n + 1) * 3 ^ (n * (n + 1)) := by
        simp [← pow_mul, mul_comm]

