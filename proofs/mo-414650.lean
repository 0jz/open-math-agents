import OMAStatements.S_mo_414650

open scoped BigOperators

namespace OMA.S_mo_414650

abbrev FirstRowNormalized (n : ℕ) :=
  {A : OrthogonalTernary (n + 1) // ∀ j, A.val 0 j = 0 ∨ A.val 0 j = 1}

def columnSign (x : ℚ) : ℚ := if x = -1 then -1 else 1

lemma normalizedRepresentative {n : ℕ} (A : OrthogonalTernary (n + 1)) :
    ∃ B : FirstRowNormalized n, SignedPermutation A B.val := by
  let t : Fin (n + 1) → ℚ := fun j => columnSign (A.val 0 j)
  have ht (j : Fin (n + 1)) : t j = 1 ∨ t j = -1 := by
    by_cases h : A.val 0 j = -1 <;> simp [t, columnSign, h]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := A.val * Matrix.diagonal t
  have hm (i j : Fin (n + 1)) : M i j = A.val i j * t j := Matrix.mul_diagonal _ _ _ _
  have hM : M.det ≠ 0 := by
    change (A.val * Matrix.diagonal t).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero A.property.2.1 (Finset.prod_ne_zero_iff.mpr ?_)
    intro j _
    rcases ht j with h | h <;> simp [h]
  have hentry i j : M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := by
    rw [hm]
    rcases A.property.1 i j with h | h | h <;> rcases ht j with h' | h' <;> norm_num [h, h']
  have horth i j (h : i ≠ j) : ∑ k, M i k * M j k = 0 := by
    rw [← A.property.2.2 i j h]
    apply Finset.sum_congr rfl
    intro k _
    rw [hm, hm]
    rcases ht k with hk | hk <;> rw [hk] <;> ring
  have hfirst j : M 0 j = 0 ∨ M 0 j = 1 := by
    rw [hm]
    rcases A.property.1 0 j with h | h | h <;> norm_num [t, columnSign, h]
  refine ⟨⟨⟨M, hentry, hM, horth⟩, hfirst⟩, ?_⟩
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 1, t, fun _ => Or.inl rfl, ht, ?_⟩
  intro i j
  simpa only [Equiv.refl_apply, one_mul] using hm i j

def encodeTwo (x : ℚ) : Fin 2 := if x = 0 then 0 else 1

def encodeThree (x : ℚ) : Fin 3 := if x = -1 then 0 else if x = 0 then 1 else 2

lemma encodeTwo_spec {x : ℚ} (h : x = 0 ∨ x = 1) :
    (if encodeTwo x = 0 then (0 : ℚ) else 1) = x := by
  rcases h with rfl | rfl <;> decide

lemma encodeThree_spec {x : ℚ} (h : x = -1 ∨ x = 0 ∨ x = 1) :
    (if encodeThree x = 0 then (-1 : ℚ) else if encodeThree x = 1 then 0 else 1) = x := by
  rcases h with rfl | rfl | rfl <;> decide

def normalizedCode {n : ℕ} (A : FirstRowNormalized n) :
    (Fin (n + 1) → Fin 2) × (Fin n → Fin (n + 1) → Fin 3) :=
  (fun j => encodeTwo (A.val.val 0 j), fun i j => encodeThree (A.val.val i.succ j))

lemma normalizedCode_injective (n : ℕ) : Function.Injective (@normalizedCode n) := by
  intro A B h
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i
  · have e := congrArg (fun c => c.1 j) h
    change encodeTwo (A.val.val 0 j) = encodeTwo (B.val.val 0 j) at e
    rw [← encodeTwo_spec (A.property j), ← encodeTwo_spec (B.property j), e]
  · have e := congrArg (fun c => c.2 k j) h
    change encodeThree (A.val.val k.succ j) = encodeThree (B.val.val k.succ j) at e
    rw [← encodeThree_spec (A.val.property.1 k.succ j),
      ← encodeThree_spec (B.val.property.1 k.succ j), e]

end OMA.S_mo_414650

open OMA.S_mo_414650

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  haveI : Finite (FirstRowNormalized n) := Finite.of_injective _ (normalizedCode_injective n)
  let f : FirstRowNormalized n → Quot (@SignedPermutation (n + 1)) := fun A => Quot.mk _ A.val
  have hf : Function.Surjective f := by
    intro q
    refine Quot.inductionOn q ?_
    intro A
    obtain ⟨B, h⟩ := normalizedRepresentative A
    exact ⟨B, (Quot.sound h).symm⟩
  refine (Nat.card_le_card_of_surjective f hf).trans ?_
  refine (Nat.card_le_card_of_injective _ (normalizedCode_injective n)).trans ?_
  simp [Nat.card_prod, Nat.card_fun, ← pow_mul, Nat.mul_comm n (n + 1)]
