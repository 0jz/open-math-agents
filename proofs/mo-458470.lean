import OMAStatements.S_mo_458470
import Mathlib

private lemma actF {k : Type} [Field k] {n : ℕ} (b c : k) (v : Fin n → k) (i : Fin n) :
    Matrix.mulVec (fun r s : Fin n => (if r = s then b else 0) + c) v i = b * v i + c * ∑ j, v j := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul]

private lemma invF {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = M.mulVec v ∘ σ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : M i j = M (σ i) (σ j) := by
  have H := congrFun (h σ (fun t => if σ j = t then 1 else 0)) i
  simpa [Matrix.mulVec, dotProduct, Function.comp_def, mul_ite] using H

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  classical
  intro k _ n hn hk
  let p : Fin n := ⟨0, by omega⟩
  let q : Fin n := ⟨1, by omega⟩
  have pq : p ≠ q := by simp [p,q]
  constructor
  · intro M
    constructor
    · intro h
      let c := M p q
      let b := M p p - c
      have E : M = fun r s => (if r = s then b else 0) + c := by
        ext i j
        by_cases hij : i = j
        · subst j
          simpa [b] using invF M h (Equiv.swap i p) i i
        · let σ := Equiv.swap i p
          have hi : σ i = p := Equiv.swap_apply_left ..
          have hj : σ j ≠ p := by rw [← hi]; exact fun e => hij (σ.injective e).symm
          have H := invF M h (Equiv.swap (σ j) q) p (σ j)
          rw [Equiv.swap_apply_of_ne_of_ne hj.symm pq, Equiv.swap_apply_left] at H
          simpa [hij,c,hi] using (invF M h σ i j).trans (by simpa [hi] using H)
      rw [E] 
      refine ⟨b + c * n,b,?_,?_⟩
      · funext i; simp [actF]
      · intro v hv; funext i; simp [actF,hv]
    · rintro ⟨a,b,ha,hb⟩
      have F (v : Fin n → k) (i : Fin n) : M.mulVec v i = b * v i + ((∑ j, v j) / n) * (a-b) := by
        let t := (∑ j, v j) / n
        let w : Fin n → k := v - t • (fun _ => (1:k))
        have hw : ∑ j, w j = 0 := by simp [w,t,Finset.sum_sub_distrib]; field_simp <;> ring
        have H := congrFun (hb w hw) i
        simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, ha, smul_eq_mul] at H
        dsimp [t] at H
        linear_combination H
      intro σ v; funext i
      simp only [Function.comp_apply,F]
      rw [Equiv.sum_comp σ v]
  · intro a b
    let c := (a-b)/(n:k)
    refine ⟨fun r s => (if r = s then b else 0) + c, ?_, ?_, ?_⟩
    · intro σ v; funext i; simp only [Function.comp_apply,actF]; rw [Equiv.sum_comp σ v]
    · funext i; simp [actF,c,hk]
    · intro v hv; funext i; simp [actF,hv]
