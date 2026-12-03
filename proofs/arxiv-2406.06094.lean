import OMAStatements.S_arxiv_2406_06094
import Mathlib

open Matrix OMA.S_arxiv_2406_06094

private lemma entry {ι : Type} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι ℤ) (U V : (Matrix ι ι ℤ)ˣ) (d : ι → ℤ) (l : ι) (n : ℤ)
    (hd : U.val * A * V.val = diagonal d) (hc : A * C = n • (1 : Matrix ι ι ℤ)) :
    d l * (V.inv * C * U.inv) l l = n := by
  have h : diagonal d * (V.inv * C * U.inv) = n • (1 : Matrix ι ι ℤ) := by
    rw [← hd]
    calc
      _ = U.val * (A * C) * U.inv := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V.val V.inv, V.val_inv, one_mul] 
      _ = _ := by rw [hc, Matrix.mul_smul, Matrix.smul_mul, mul_one, U.val_inv]
  simpa only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply_eq, zsmul_eq_mul, mul_one, Int.cast_id] using congrArg (fun M : Matrix ι ι ℤ => M l l) h

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  intro ι _ _ A B U V d l hpos _ hd hb
  constructor
  · intro C n hc
    exact ⟨_, (entry A C U V d l n hd hc).symm⟩
  · intro p hp
    by_contra! h
    choose k v hv using h
    let C : Matrix ι ι ℤ := fun i j => v j (some i)
    have he : B = (p : ℤ) • C := by
      ext i j
      rw [Matrix.smul_apply]
      simpa [dualColumn, omittedDirection, C] using congrFun (hv j) (some i)
    have e := entry A B U V d l (d l) hd hb
    rw [he, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply] at e
    let x := (V.inv * C * U.inv) l l
    change d l * ((p : ℤ) * x) = d l at e
    have hh : (p : ℤ) * x = 1 := by
      apply mul_left_cancel₀ (ne_of_gt (hpos l))
      simpa using e
    have hdiv : (p : ℤ) ∣ 1 := ⟨x, hh.symm⟩
    have hh' : p ∣ 1 := by exact_mod_cast hdiv
    exact hp.not_dvd_one hh'
