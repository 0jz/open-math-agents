import OMAStatements.S_mo_10449

open Polynomial

lemma OMA.finiteRing_rootless (B : Type) [CommRing B] [Nontrivial B] [Finite B] :
    ∃ p : Polynomial B, p.Monic ∧ ∀ b : B, p.eval b ≠ 0 := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let f : B → Polynomial B := fun b => X - C b
  let q : Polynomial B := ∏ b : B, f b
  have hf (b : B) : (f b).Monic := monic_X_sub_C b
  have hq : q.Monic := monic_prod_X_sub_C id Finset.univ
  have hd : q.natDegree = Fintype.card B := by
    change (∏ b : B, f b).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun b _ => hf b)]
    simp [f]
  have hz (b : B) : q.eval b = 0 := by
    change (∏ a : B, f a).eval b = 0
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [f])
  refine ⟨q + 1, hq.add_of_left ?_, fun b => ?_⟩
  · rw [degree_one, degree_eq_natDegree hq.ne_zero, hd]
    simpa using (Fintype.card_pos (α := B))
  · rw [eval_add, hz, eval_one, zero_add]
    exact one_ne_zero

theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  intro A B _ _ _ _ _ _
  let : Finite B := Module.finite_of_finite A
  exact OMA.finiteRing_rootless B
