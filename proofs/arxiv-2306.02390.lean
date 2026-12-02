import OMAStatements.S_arxiv_2306_02390
import Mathlib
open OMA.S_arxiv_2306_02390
private lemma expo {F : Type} (A : Matrix (Fin 9) (Fin 9) F) : A.transpose = Matrix.of ![fun i => A i 0, fun i => A i 1, fun i => A i 2, fun i => A i 3, fun i => A i 4, fun i => A i 5, fun i => A i 6, fun i => A i 7, fun i => A i 8] := by ext i j; fin_cases i <;> rfl
private lemma id9 {F : Type} [Field F] : (1 : Matrix (Fin 9) (Fin 9) F) = !![1,0,0,0,0,0,0,0,0;0,1,0,0,0,0,0,0,0;0,0,1,0,0,0,0,0,0;0,0,0,1,0,0,0,0,0;0,0,0,0,1,0,0,0,0;0,0,0,0,0,1,0,0,0;0,0,0,0,0,0,1,0,0;0,0,0,0,0,0,0,1,0;0,0,0,0,0,0,0,0,1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
set_option maxHeartbeats 2000000 in
private lemma facts {F : Type} [Field F] (h : (2:F) ≠ 0) (a:F) (ha:a≠0) :
 xbar F a ^ 2=1 ∧ ybar F ^ 3=1 ∧ J F * J F = 1 ∧ (xbar F a).transpose*J F*xbar F a=J F ∧ (ybar F).transpose*J F*ybar F=J F ∧ (xbar F a*ybar F).trace=-(a+a⁻¹) := by
  repeat' constructor
  all_goals simp [pow_three,sq,id9,expo,xbar,ybar,J, Matrix.cons_mul, Matrix.vecMul_cons, Matrix.empty_mul, Matrix.trace, Fin.sum_univ_succ, h,ha]
  all_goals first | (congr 1 <;> (repeat' first | apply congrArg₂ Matrix.vecCons | rfl) <;> field_simp [h,ha] <;> ring) | (field_simp [h,ha] <;> ring)
  all_goals simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
 intro F _ h a ha
 obtain ⟨hx,hy,hj,hxj,hyj,ht⟩ := facts h a ha
 refine ⟨hx,hy,?_,hxj,hyj,ht⟩
 have hc := congrArg Matrix.det hy
 have hd := congrArg Matrix.det hj
 have he := congrArg Matrix.det hyj
 simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_pow, Matrix.det_one] at hc hd he
 have hj0 : (J F).det ≠ 0 := by intro hz; simp [hz] at hd
 have hs : (ybar F).det ^ 2 = 1 := by apply mul_right_cancel₀ hj0; linear_combination he
 rwa [pow_succ, hs, one_mul] at hc
