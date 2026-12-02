import OMAStatements.S_mo_396525
import Mathlib

namespace OMA.P396525

def V (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | (∀ i, ∑ j, A i j = 0) ∧ ∀ j, ∑ i, A i j = 0}
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [Matrix.add_apply, Finset.sum_add_distrib, ha.1 i, hb.1 i]
    · simp [Matrix.add_apply, Finset.sum_add_distrib, ha.2 j, hb.2 j]
  zero_mem' := by
    refine ⟨fun i => ?_, fun j => ?_⟩ <;> simp
  smul_mem' := by
    intro c a ha
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [Matrix.smul_apply, ← Finset.mul_sum, ha.1 i]
    · simp [Matrix.smul_apply, ← Finset.mul_sum, ha.2 j]

def res (m : ℕ) : V (m + 1) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A := Matrix.of fun i j => A.1 i.castSucc j.castSucc
  map_add' a b := by ext i j; simp
  map_smul' c a := by ext i j; simp

lemma res_inj (m : ℕ) : Function.Injective (res m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  have h0 : ∀ i j : Fin m, A.1 i.castSucc j.castSucc = 0 := by
    intro i j
    have := congrArg (fun B : Matrix (Fin m) (Fin m) ℝ => B i j) hA
    simpa [res] using this
  have hrow := A.2.1
  have hcol := A.2.2
  have h1 : ∀ i : Fin m, A.1 i.castSucc (Fin.last m) = 0 := by
    intro i
    have := hrow i.castSucc
    rw [Fin.sum_univ_castSucc] at this
    simpa [h0] using this
  have h2 : ∀ j : Fin m, A.1 (Fin.last m) j.castSucc = 0 := by
    intro j
    have := hcol j.castSucc
    rw [Fin.sum_univ_castSucc] at this
    simpa [h0] using this
  have h3 : A.1 (Fin.last m) (Fin.last m) = 0 := by
    have := hcol (Fin.last m)
    rw [Fin.sum_univ_castSucc] at this
    simpa [h1] using this
  apply Subtype.ext
  ext i j
  show A.1 i j = 0
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact h3
    | cast j => exact h2 j
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact h1 i
    | cast j => exact h0 i j

lemma finrank_V (n : ℕ) : Module.finrank ℝ (V n) ≤ (n - 1) ^ 2 := by
  cases n with
  | zero =>
    exact (Submodule.finrank_le (V 0)).trans (by simp [Module.finrank_matrix])
  | succ m =>
    have := LinearMap.finrank_le_finrank_of_injective (res_inj m)
    simp only [Module.finrank_matrix, Fintype.card_fin] at this
    simpa [sq] using this

lemma permMatrix_row (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j, σ.permMatrix ℝ i j = 1 :=
  sum_row_of_mem_doublyStochastic permMatrix_mem_doublyStochastic i

lemma permMatrix_col (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i, σ.permMatrix ℝ i j = 1 :=
  sum_col_of_mem_doublyStochastic permMatrix_mem_doublyStochastic j

end OMA.P396525

open OMA.P396525 in
theorem OMA.solution : type_of% @OMA.S_mo_396525.main := by
  intro n M h0 hr hc
  classical
  set S : Set (Matrix (Fin n) (Fin n) ℝ) := {x | ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ = x}
    with hS
  have hMd : M ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := (mem_doublyStochastic_iff_sum).2 ⟨h0, hr, hc⟩
  rw [doublyStochastic_eq_convexHull_permMatrix, convexHull_eq_union] at hMd
  simp only [Set.mem_iUnion, exists_prop] at hMd
  obtain ⟨t, hts, hti, hMt⟩ := hMd
  have htne : t.Nonempty := by
    rcases Finset.eq_empty_or_nonempty t with h | h
    · subst h; simp at hMt
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 := ⟨t.card - 1, by
    have := htne.card_pos; omega⟩
  have hfr : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → Matrix (Fin n) (Fin n) ℝ)))
      = m := hti.finrank_vectorSpan (by simpa using hm)
  have hle : vectorSpan ℝ (Set.range ((↑) : t → Matrix (Fin n) (Fin n) ℝ)) ≤ V n := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    obtain ⟨σ, hσ⟩ := hts a'.2
    obtain ⟨τ, hτ⟩ := hts b'.2
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib]
      rw [← hσ, ← hτ, permMatrix_row, permMatrix_row, sub_self]
    · simp only [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib]
      rw [← hσ, ← hτ, permMatrix_col, permMatrix_col, sub_self]
  have hmV : m ≤ (n - 1) ^ 2 := by
    have := Submodule.finrank_mono hle
    rw [hfr] at this
    exact this.trans (finrank_V n)
  obtain ⟨w, hw0, hw1, hwM⟩ := (Finset.mem_convexHull').1 hMt
  let e := t.equivFin
  have hmem : ∀ i : Fin t.card, ((e.symm i : t) : Matrix (Fin n) (Fin n) ℝ) ∈ S :=
    fun i => hts (e.symm i).2
  refine ⟨t.card, fun i => w (e.symm i), fun i => (hmem i).choose, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    have h1 : ((m + 1 : ℕ) : ℤ) ≤ (((n - 1 : ℕ) : ℤ)) ^ 2 + 1 := by
      have : (m : ℤ) ≤ ((n - 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hmV
      push_cast; linarith
    refine h1.trans ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [this]
  · intro i; exact hw0 _ (e.symm i).2
  · rw [← hw1, ← Finset.sum_coe_sort t]
    exact Equiv.sum_comp e.symm (fun x : t => w x)
  · have hch : ∀ i, (hmem i).choose.permMatrix ℝ = ((e.symm i : t) : Matrix (Fin n) (Fin n) ℝ) :=
      fun i => (hmem i).choose_spec
    simp_rw [hch]
    rw [← hwM, ← Finset.sum_coe_sort t]
    exact Equiv.sum_comp e.symm (fun x : t => w x • (x : Matrix (Fin n) (Fin n) ℝ))
