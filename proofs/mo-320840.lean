import OMAStatements.S_mo_320840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320840.main := by
  intro n A hA O hO i j
  have hmem : ∀ x, x ∈ O i ↔ x ∈ OMA.S_mo_320840.orbit A i := by
    intro x
    rw [← hO i]
    exact Finset.mem_coe.symm
  have hstep : ∀ x ∈ O i, OMA.S_mo_320840.simpleReflection A i x ∈ O i := by
    intro x hx
    rw [hmem] at hx ⊢
    exact Relation.ReflTransGen.tail hx ⟨i, rfl⟩
  have hinv : ∀ x : Fin n → ℚ, OMA.S_mo_320840.simpleReflection A i
      (OMA.S_mo_320840.simpleReflection A i x) = x := by
    intro x
    funext k
    simp only [OMA.S_mo_320840.simpleReflection, hA i]
    ring
  have hbase : (Pi.single i 1 : Fin n → ℚ) ∈ O i := by
    rw [hmem]
    exact Relation.ReflTransGen.refl
  have hsum : ∑ x ∈ O i, x i * x j = ∑ x ∈ O i,
      (OMA.S_mo_320840.simpleReflection A i x) i *
        (OMA.S_mo_320840.simpleReflection A i x) j := by
    refine Finset.sum_nbij' (OMA.S_mo_320840.simpleReflection A i)
      (OMA.S_mo_320840.simpleReflection A i) hstep hstep (fun x _ => hinv x)
      (fun x _ => hinv x) ?_
    intro x _
    rw [hinv x]
  have hsum2 : ∑ x ∈ O i, x i * x j =
      - ∑ x ∈ O i, x i * x j + A i j * ∑ x ∈ O i, (x i)^2 := by
    conv_lhs => rw [hsum]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [OMA.S_mo_320840.simpleReflection, hA i]
    ring
  have hpos : 0 < ∑ x ∈ O i, (x i)^2 := by
    apply Finset.sum_pos' (fun x _ => sq_nonneg _)
    exact ⟨Pi.single i 1, hbase, by simp⟩
  rw [eq_div_iff hpos.ne']
  linarith
