import OMAStatements.S_mo_248275
import Mathlib

variable (K : Type) [Field K]
abbrev M := Matrix (Fin 2) (Fin 2) K
def T : Subalgebra K (M K) where
  carrier := {x | x 0 1 = 0}
  add_mem' := by intro a b ha hb; change a 0 1 + b 0 1 = 0; rw [show a 0 1 = 0 from ha, show b 0 1 = 0 from hb, add_zero]
  mul_mem' := by intro a b ha hb; change (a*b) 0 1 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, show a 0 1 = 0 from ha, show b 0 1 = 0 from hb]
  algebraMap_mem' := by intro r; simp [Matrix.algebraMap_eq_diagonal]
def D (i : Fin 2) : Submodule K (T K) where
  carrier := {x | x.val i i = 0}
  add_mem' := by intro a b ha hb; change a.val i i + b.val i i = 0; rw [show a.val i i = 0 from ha, show b.val i i = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by intro r a ha; change r * a.val i i = 0; rw [show a.val i i = 0 from ha, mul_zero]
lemma diag (a b : T K) (i : Fin 2) : (a*b).val i i = a.val i i * b.val i i := by
  change (a.val*b.val) i i = _
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, show a.val 0 1 = 0 from a.property, show b.val 0 1 = 0 from b.property]
lemma ideal (i : Fin 2) : OMA.S_mo_248275.IsTwoSided (D K i) := by
  intro a x hx; change x.val i i = 0 at hx; change (a*x).val i i = 0 ∧ (x*a).val i i = 0; simp [diag, hx]
def E {K : Type} [Field K] (a b c : K) : T K := ⟨!![a,0;b,c], rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K inst
  let I := D K 1
  let J := D K 0
  let e := E (1:K) 0 0
  let f := E (0:K) 0 1
  have he : e ∈ I := rfl
  have hf : f ∈ J := rfl
  have re (x : T K) (h : x ∈ I) : x*e = x := by
    change x.val 1 1 = 0 at h
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [e,E,Matrix.mul_apply,Fin.sum_univ_two,h,show x.val 0 1 = 0 from x.property]
  have lf (x : T K) (h : x ∈ J) : f*x = x := by
    change x.val 0 0 = 0 at h
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [f,E,Matrix.mul_apply,Fin.sum_univ_two,h,show x.val 0 1 = 0 from x.property]
  have z : I*J ≤ ⊥ := by
    apply Submodule.mul_le.mpr; intro x hx y hy
    change x.val 1 1 = 0 at hx; change y.val 0 0 = 0 at hy
    change x*y = 0; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hx,hy,show x.val 0 1 = 0 from x.property,show y.val 0 1 = 0 from y.property]
  refine ⟨T K, inferInstance, inferInstance, I,J,ideal K 1,ideal K 0, le_antisymm (Submodule.mul_le.mpr fun x hx y hy => (ideal K 1 x y hy).1) ?_, le_antisymm (Submodule.mul_le.mpr fun x hx y hy => (ideal K 0 x y hy).1) ?_,bot_unique z,le_antisymm ?_ ?_, ?_,bot_unique ?_⟩
  · intro x hx; exact re x hx ▸ Submodule.mul_mem_mul hx he
  · intro x hx; exact lf x hx ▸ Submodule.mul_mem_mul hf hx
  · apply Submodule.mul_le.mpr; intro x hx y hy; exact ⟨(ideal K 1 x y hy).1,(ideal K 0 y x hx).2⟩
  · intro x hx; exact re x hx.1 ▸ Submodule.mul_mem_mul hx.2 he
  · intro h; have hm : E (0:K) 1 0 ∈ I ⊓ J := ⟨rfl,rfl⟩; rw [h] at hm; have hh := congrArg (fun x : T K => x.val 1 0) (show E (0:K) 1 0 = 0 from hm); exact one_ne_zero hh
  · exact Submodule.mul_le.mpr fun x hx y hy => z (Submodule.mul_mem_mul hx.1 hy.2)
