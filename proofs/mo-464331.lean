import OMAStatements.S_mo_464331
import Mathlib
open Set Filter Topology OMA.S_mo_464331

theorem OMA.solution : type_of% @OMA.S_mo_464331.main := by
  have hc : closure U = K := by
    apply le_antisymm
    · apply closure_minimal
      · intro p hp
        change |p.1| ≤ p.2
        exact le_of_lt hp
      · exact isClosed_le continuous_fst.abs continuous_snd
    · intro p hp
      apply Metric.mem_closure_iff.mpr
      intro ε he
      refine ⟨(p.1,p.2+ε/2), ?_, ?_⟩
      · change |p.1| < p.2+ε/2
        change |p.1| ≤ p.2 at hp
        linarith
      · simp [Prod.dist_eq, Real.dist_eq, abs_of_pos he, he, max_lt_iff] <;> linarith
  have heq : closure surface = K ×ˢ ({0} : Set ℝ) := by rw [surface, closure_prod_eq, hc, isClosed_singleton.closure_eq]
  refine ⟨isOpen_lt continuous_fst.abs continuous_snd, heq, ?_, ⟨fun _ => ((0,0),1), continuous_const, fun _ => rfl⟩, ?_, ?_⟩
  · rw [heq]
    refine ⟨{ toFun := fun p => ⟨((p.val.1,p.val.2+|p.val.1|),0), ?_⟩
              invFun := fun q => ⟨(q.val.1.1,q.val.1.2-|q.val.1.1|), ?_⟩
              left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
    · change |(p.val).1| ≤ (p.val).2 + |(p.val).1| ∧ (0:ℝ) = 0
      have h : 0 ≤ p.val.2 := p.property
      exact ⟨by linarith, rfl⟩
    · change 0 ≤ (q.val).1.2 - |(q.val).1.1|
      exact sub_nonneg.mpr q.property.1
    · intro p; apply Subtype.ext; simp
    · intro q
      apply Subtype.ext
      have h : q.val.2 = 0 := q.property.2
      apply Prod.ext
      · simp
      · simp [h] 
    · fun_prop
    · fun_prop
  · rw [heq]; exact ⟨by change |(0:ℝ)| ≤ 0; simp, rfl⟩
  · rintro ⟨c,v,h0,hmem,hd,hv⟩
    rw [heq] at hmem
    have d := hd.hasFDerivAt
    have dx := (hasFDerivAt_fst (𝕜 := ℝ)).comp 0
      ((hasFDerivAt_fst (𝕜 := ℝ)).comp 0 d)
    have dy := (hasFDerivAt_snd (𝕜 := ℝ)).comp 0
      ((hasFDerivAt_fst (𝕜 := ℝ)).comp 0 d)
    have dz := (hasFDerivAt_snd (𝕜 := ℝ)).comp 0 d
    have hx : HasDerivAt (fun t => (c t).1.1) v.1.1 0 := by simpa [Function.comp_def] using dx.hasDerivAt
    have hy : HasDerivAt (fun t => (c t).1.2) v.1.2 0 := by simpa [Function.comp_def] using dy.hasDerivAt
    have hz : HasDerivAt (fun t => (c t).2) v.2 0 := by simpa [Function.comp_def] using dz.hasDerivAt
    have m₁ : IsLocalMin (fun t => (c t).1.2 + (c t).1.1) 0 := by
      filter_upwards [hmem] with t ht
      have h : |(c t).1.1| ≤ (c t).1.2 := ht.1
      simp [h0]; linarith [(abs_le.mp h).1]
    have m₂ : IsLocalMin (fun t => (c t).1.2 - (c t).1.1) 0 := by
      filter_upwards [hmem] with t ht
      have h : |(c t).1.1| ≤ (c t).1.2 := ht.1
      simp [h0]; linarith [(abs_le.mp h).2]
    have m₃ : IsLocalMin (fun t => (c t).2) 0 := by
      filter_upwards [hmem] with t ht
      have h : (c t).2 = 0 := ht.2
      simp [h0,h]
    have a := m₁.deriv_eq_zero
    have b := m₂.deriv_eq_zero
    have e := m₃.deriv_eq_zero
    have a' := (hy.add hx).deriv.symm.trans a
    have b' := (hy.sub hx).deriv.symm.trans b
    rw [hz.deriv] at e
    apply hv
    ext <;> simp_all <;> linarith
