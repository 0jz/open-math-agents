import OMAStatements.S_arxiv_2505_21373
import Mathlib

open OMA.S_arxiv_2505_21373
namespace LensProof
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
private lemma entries (A : M) (n k : ℤ) : DbNeg n * A * DaPow k = !![A 0 0, A 0 0*k+A 0 1; n*A 0 0+A 1 0, (n*A 0 0+A 1 0)*k+n*A 0 1+A 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [DbNeg, DaPow, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
private lemma flipE (A : M) (ha : A.det = 1) : J*A⁻¹*J = !![A 0 0, -A 1 0; -A 0 1, A 1 1] := by
  rw [Matrix.inv_def, ha, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
private lemma reach {A B : M} (ha : A.det = 1) (hb : B.det = 1) (hp : A 0 0 = B 0 0) (hq : Int.ModEq (A 0 0) (A 1 0) (B 1 0)) : OneStep A B := by
  obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp hq
  rw [Matrix.det_fin_two] at ha hb
  rw [←hp] at hb
  have hq' : B 1 0 = n*A 0 0 + A 1 0 := by linarith [mul_comm n (A 0 0)]
  let s := n*A 0 1 + A 1 1
  have h1 : A 0 0*s - A 0 1*B 1 0 = 1 := by dsimp [s]; rw [hq']; linear_combination ha
  refine Or.inl ⟨n,s*B 0 1-A 0 1*B 1 1, ?_⟩
  rw [entries]
  ext i j
  fin_cases i <;> fin_cases j
  · exact hp.symm
  · change B 0 1 = A 0 0 * _ + A 0 1
    linear_combination -(B 0 1)*h1 + (A 0 1)*hb
  · exact hq'
  · change B 1 1 = (n*A 0 0+A 1 0)*_ + n*A 0 1 + A 1 1
    rw [←hq']; linear_combination -(B 1 1)*h1 + s*hb
private lemma invpair (A : M) (ha : A.det = 1) : Int.ModEq (A 0 0) (A 1 0 * -A 0 1) 1 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨A 1 1, ?_⟩
  rw [Matrix.det_fin_two] at ha
  linear_combination -ha
end LensProof

open LensProof
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := by
  intro A B ha hb u v
  clear u v
  constructor
  · intro hr
    have aux : B.det = 1 ∧ A 0 0 = B 0 0 ∧ ((Int.ModEq (A 0 0) (A 1 0) (B 1 0) ∧ Int.ModEq (A 0 0) (-A 0 1) (-B 0 1)) ∨ (Int.ModEq (A 0 0) (-A 0 1) (B 1 0) ∧ Int.ModEq (A 0 0) (A 1 0) (-B 0 1))) := by
      clear hb
      induction hr with
      | refl => exact ⟨ha,rfl,Or.inl ⟨rfl,rfl⟩⟩
      | @tail C D _ h ih =>
        obtain ⟨hc,hp,hs⟩ := ih
        rcases h with ⟨n,k,rfl⟩ | rfl
        · rw [entries]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          refine ⟨?_,hp,?_⟩
          · rw [Matrix.det_fin_two] at hc ⊢; simp; linear_combination hc
          · have e : Int.ModEq (A 0 0) (C 1 0) (n*C 0 0+C 1 0) := Int.modEq_iff_dvd.mpr ⟨n,by rw [hp]; ring⟩
            have f : Int.ModEq (A 0 0) (-C 0 1) (-(C 0 0*k+C 0 1)) := Int.modEq_iff_dvd.mpr ⟨-k,by rw [hp]; ring⟩
            exact hs.imp (fun ⟨a,b⟩ => ⟨a.trans e,b.trans f⟩) (fun ⟨a,b⟩ => ⟨a.trans e,b.trans f⟩)
        · rw [flipE C hc]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg]
          refine ⟨?_,hp,hs.elim (fun ⟨a,b⟩ => Or.inr ⟨b,a⟩) (fun ⟨a,b⟩ => Or.inl ⟨b,a⟩)⟩
          rw [Matrix.det_fin_two] at hc ⊢; simp; linear_combination hc
    refine ⟨aux.2.1,aux.2.2.imp And.left (fun h => ?_)⟩
    exact (h.1.symm.mul_left _).trans (invpair A ha)
  · rintro ⟨hp,hq|hq⟩
    · exact .single (reach ha hb hp hq)
    · let C := J*A⁻¹*J
      have he : C = _ := flipE A ha
      have hc : C.det = 1 := by rw [he, Matrix.det_fin_two]; simp; rw [Matrix.det_fin_two] at ha; linear_combination ha
      apply Relation.ReflTransGen.trans (Relation.ReflTransGen.single (show OneStep A C from Or.inr rfl))
      apply Relation.ReflTransGen.single
      apply reach hc hb (by rw [he]; exact hp)
      rw [he]; change Int.ModEq (A 0 0) (-A 0 1) (B 1 0)
      have t := (hq.symm.mul_left (-A 0 1)).trans (show Int.ModEq (A 0 0) (-A 0 1*(A 1 0*B 1 0)) (1*B 1 0) by convert (invpair A ha).mul_right (B 1 0) using 1 <;> ring)
      simpa using t
