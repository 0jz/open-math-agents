import OMAStatements.S_mo_168459

open scoped Matrix
open Matrix OMA.S_mo_168459

namespace ThetaObstruction

abbrev K := ZMod 2
abbrev S := Fin 2 ⊕ Fin 2
abbrev Small := Matrix (Fin 2) (Fin 2) K
abbrev Large := Matrix S S K
abbrev G := Matrix.GeneralLinearGroup (Fin 4) ℤ

def swap : Small := !![0, 1; 1, 0]

lemma swap_sq : swap * swap = 1 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma diag_aux : ∀ a b : Small, a * b = 1 → a * swap = swap * bᵀ := by
  decide

def red {n : Type} [Fintype n] [DecidableEq n] :
    Matrix n n ℤ →+* Matrix n n K := (Int.castRingHom K).mapMatrix

def reorder : Matrix (Fin 4) (Fin 4) ℤ ≃+* Matrix S S ℤ :=
  Matrix.reindexRingEquiv ℤ (finSumFinEquiv : S ≃ Fin 4).symm

def reduceM (m : Matrix (Fin 4) (Fin 4) ℤ) : Large := red (reorder m)

lemma reduce_blocks (a b c d : Matrix (Fin 2) (Fin 2) ℤ) :
    reduceM (blocks a b c d) = fromBlocks (red a) (red b) (red c) (red d) := by
  have h : reorder (blocks a b c d) = fromBlocks a b c d := by
    change Matrix.reindex (finSumFinEquiv : S ≃ Fin 4).symm finSumFinEquiv.symm
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks a b c d)) = _
    exact (Matrix.reindex (finSumFinEquiv : S ≃ Fin 4) finSumFinEquiv).symm_apply_apply _
  rw [reduceM, h]
  exact fromBlocks_map a b c d (Int.castRingHom K)

def bar (g : G) : Large := reduceM g.val

@[simp] lemma bar_one : bar 1 = 1 := by
  change red (reorder 1) = 1
  simp

@[simp] lemma bar_mul (g h : G) : bar (g * h) = bar g * bar h := by
  change red (reorder (g.val * h.val)) = red (reorder g.val) * red (reorder h.val)
  simp

-- The first two columns lie in one of three distinguished planes over K.
def good (X : Large) : Prop :=
  X.toBlocks₁₁ = 0 ∨ X.toBlocks₂₁ = 0 ∨ X.toBlocks₁₁ = swap * X.toBlocks₂₁

def stable : Subgroup G where
  carrier := {g | ∀ X, good (bar g * X) ↔ good X}
  one_mem' := by
    change ∀ X, good (bar 1 * X) ↔ good X
    simp
  mul_mem' := by
    intro a b ha hb X
    change ∀ Y, good (bar a * Y) ↔ good Y at ha
    change ∀ Y, good (bar b * Y) ↔ good Y at hb
    change good (bar (a * b) * X) ↔ good X
    rw [bar_mul, mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha X
    change ∀ Y, good (bar a * Y) ↔ good Y at ha
    have h : good (bar a * (bar a⁻¹ * X)) ↔ good (bar a⁻¹ * X) := ha _
    rw [← mul_assoc, ← bar_mul, mul_inv_cancel, bar_one, one_mul] at h
    exact h.symm

lemma stable_of_forward {g : G} (h : ∀ X, good X → good (bar g * X)) : g ∈ stable := by
  let f : {X : Large // good X} → {X : Large // good X} :=
    fun X => ⟨bar g * X.val, h _ X.property⟩
  have hinj : Function.Injective (fun X : Large => bar g * X) := by
    intro X Y e
    have step := congrArg (fun Z : Large => bar g⁻¹ * Z) e
    simpa only [← mul_assoc, ← bar_mul, inv_mul_cancel, bar_one, one_mul] using step
  have hf : Function.Injective f := by
    intro X Y e
    apply Subtype.ext
    exact hinj (congrArg Subtype.val e)
  have hs := Finite.surjective_of_injective hf
  intro X
  refine ⟨?_, h X⟩
  intro hX
  obtain ⟨Y, hY⟩ := hs ⟨bar g * X, hX⟩
  have he : Y.val = X := hinj (congrArg Subtype.val hY)
  exact he ▸ Y.property

lemma good_J (X : Large) (hX : good X) : good (fromBlocks 0 1 1 0 * X) := by
  rw [← fromBlocks_toBlocks X]
  simp only [good, fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁,
    zero_mul, one_mul, zero_add, add_zero]
  rcases hX with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (by rw [h, ← mul_assoc, swap_sq, one_mul]))

lemma good_diag (a b : Small) (hab : a * b = 1) (X : Large) (hX : good X) :
    good (fromBlocks a 0 0 bᵀ * X) := by
  rw [← fromBlocks_toBlocks X]
  simp only [good, fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁,
    zero_mul, zero_add, add_zero]
  rcases hX with h | h | h
  · exact Or.inl (by rw [h, mul_zero])
  · exact Or.inr (Or.inl (by rw [h, mul_zero]))
  · exact Or.inr (Or.inr (by rw [h, ← mul_assoc, diag_aux a b hab, mul_assoc]))

lemma good_shear (s : K) (X : Large) (hX : good X) :
    good (fromBlocks 1 (s • swap) 0 1 * X) := by
  have hs : ∀ t : K, t = 0 ∨ t = 1 := by decide
  rcases hs s with hs | hs
  · simpa [hs, fromBlocks_one] using hX
  rw [hs, one_smul, ← fromBlocks_toBlocks X]
  simp only [good, fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁,
    zero_mul, one_mul, zero_add]
  rcases hX with h | h | h
  · exact Or.inr (Or.inr (by rw [h, zero_add]))
  · exact Or.inr (Or.inl h)
  · left
    rw [h]
    ext i j
    exact CharTwo.add_self_eq_zero _

lemma even_red {z : ℤ} (h : Even z) : (z : K) = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_add, CharTwo.add_self_eq_zero]

lemma shear_eq (B : Matrix (Fin 2) (Fin 2) ℤ) (h : B.IsSymm)
    (he : ∀ i, Even (B i i)) : red B = ((B 0 1 : ℤ) : K) • swap := by
  have h10 : B 1 0 = B 0 1 := congrFun (congrFun h 0) 1
  ext i j
  fin_cases i <;> fin_cases j
  · change ((B 0 0 : ℤ) : K) = _
    rw [even_red (he 0)]
    simp [swap]
  · change ((B 0 1 : ℤ) : K) = _
    simp [swap]
  · change ((B 1 0 : ℤ) : K) = _
    rw [h10]
    simp [swap]
  · change ((B 1 1 : ℤ) : K) = _
    rw [even_red (he 1)]
    simp [swap]

lemma generators_stable : generators ⊆ stable := by
  intro g hg
  apply stable_of_forward
  intro X hX
  change g.val = blocks 0 1 (-1) 0 ∨ _ at hg
  rcases hg with h | ⟨A, h⟩ | ⟨B, hs, he, h⟩
  · rw [bar, h, reduce_blocks, map_zero, map_one, map_neg, map_one]
    have hn : -(1 : Small) = 1 := by decide
    rw [hn]
    exact good_J X hX
  · rw [bar, h, reduce_blocks, map_zero]
    change good (fromBlocks (red A.val) 0 0 (red (A⁻¹).val)ᵀ * X)
    apply good_diag _ _ _ X hX
    have hab : A.val * (A⁻¹).val = 1 := A.val_inv
    rw [← map_mul, hab, map_one]
  · rw [bar, h, reduce_blocks, map_one, map_zero, shear_eq B hs he]
    exact good_shear _ X hX

lemma E_not_good : ¬ good (reduceM E) := by
  unfold good
  decide

end ThetaObstruction

open ThetaObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168459.main) := by
  rintro ⟨M, hM, hE⟩
  have h : M ∈ stable := (Subgroup.closure_le stable).mpr generators_stable hM
  have h1 : good 1 := by
    unfold good
    right; left
    decide
  have hg := (h 1).mpr h1
  rw [mul_one, bar, hE] at hg
  exact E_not_good hg