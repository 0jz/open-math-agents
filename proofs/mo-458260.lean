import OMAStatements.S_mo_458260
import Mathlib
open OMA.S_mo_458260 ComplexConjugate
private noncomputable def rot (s t : Circle) (x : O) : O := ((s:ℂ)*x.1, fun i => (t:ℂ)*x.2 i)
private lemma nr (s t : Circle) (x : O) : n (rot s t x) = n x := by simp [n,rot,Complex.normSq_eq_norm_sq,norm_mul,Circle.norm_coe]
private noncomputable def R (s : Circle) (p : D) : D := (p.1, ![rot s (s^3) (p.2 0),rot (s^4) ((s^2)⁻¹) (p.2 1),rot (s^5) s⁻¹ (p.2 2)])
private lemma compat (s : Circle) (x y : O) : prodO (rot s (s^3) x) (rot (s^4) ((s^2)⁻¹) y) = rot (s^5) s⁻¹ (prodO x y) := by
  have h : (s:ℂ) ≠ 0 := Circle.coe_ne_zero s
  ext1
  · simp [prodO,rot,Fin.sum_univ_three, Circle.coe_inv, Circle.coe_pow, map_mul,map_inv₀,map_pow, ← Circle.coe_inv_eq_conj] <;> field_simp <;> ring
  · funext i
    simp [prodO,rot,Circle.coe_inv,Circle.coe_pow,map_mul,map_sub,map_inv₀,map_pow, ← Circle.coe_inv_eq_conj] <;> field_simp <;> ring
private lemma good (s : Circle) (p : Plane) : valid (R s p.val) := by
  obtain ⟨a,b,c,d,e,h⟩ := p.property
  refine ⟨a,b,?_,?_,?_,?_⟩
  · simpa [R,nr] using c
  · simpa [R,nr] using d
  · simpa [R,nr] using e
  · change prodO _ _ = _ • _
    dsimp [R]; rw [compat,h]; ext i <;> simp [rot,mul_left_comm,mul_comm,mul_assoc]
private noncomputable def F (s : Circle) (p : Plane) : Plane := ⟨R s p.val,good s p⟩
private def point (i : Fin 3) : Plane := ⟨(fun j => if j=i then 1 else 0,0), by fin_cases i <;> simp [valid,n,prodO,Fin.forall_fin_succ] <;> rfl⟩
private lemma fix (p : Plane) (h : ∀ s, F s p = p) : ∃ i, p = point i := by
  have kill (s : Circle) (i : Fin 3) := congrArg (fun q : Plane => q.val.2 i) (h s)
  let s := Circle.exp (2*Real.pi/7)
  have prim : IsPrimitiveRoot (s:ℂ) 7 := by
    convert Complex.isPrimitiveRoot_exp 7 (by decide) using 1; simp [s,Circle.coe_exp]; congr 1; ring
  have K {z x : ℂ} (nz : z ≠ 1) (hx : z*x=x) : x=0 := by rcases mul_eq_zero.mp (show (z-1)*x=0 by linear_combination hx) with h'|h'; exact False.elim (nz (sub_eq_zero.mp h')); exact h'
  have n1 := prim.ne_one (by decide)
  have n2 := prim.pow_ne_one_of_pos_of_lt (l:=2) (by decide) (by decide)
  have n3 := prim.pow_ne_one_of_pos_of_lt (l:=3) (by decide) (by decide)
  have n4 := prim.pow_ne_one_of_pos_of_lt (l:=4) (by decide) (by decide)
  have n5 := prim.pow_ne_one_of_pos_of_lt (l:=5) (by decide) (by decide)
  have hs : ∀ i, p.val.2 i = 0 := by
    intro i
    have a := kill s i
    fin_cases i <;> apply Prod.ext <;> first | (apply K _ (congrArg Prod.fst a); simpa using n1) | (apply K _ (congrArg Prod.fst a); simpa using n4) | (apply K _ (congrArg Prod.fst a); simpa using n5) | (funext j; apply K _ (congrArg (fun v : O => v.2 j) a); first | simpa using n3 | simpa using n2 | simpa using n1)
  obtain ⟨a,b,c,d,e,_⟩ := p.property
  simp [hs,n] at c d e
  have mk (i : Fin 3) (hh : ∀ j, p.val.1 j = if j=i then 1 else 0) : ∃ i, p = point i := ⟨i,Subtype.ext (Prod.ext (funext hh) (funext hs))⟩
  change p.val.1 0 + p.val.1 1 + p.val.1 2 = 1 at a
  change (p.val.1 0 = 0 ∨ p.val.1 1 = 0) at c
  change (p.val.1 1 = 0 ∨ p.val.1 2 = 0) at d
  change (p.val.1 0 = 0 ∨ p.val.1 2 = 0) at e
  have aux (i : Fin 3) (u : p.val.1 0 = if 0=i then 1 else 0) (v : p.val.1 1 = if 1=i then 1 else 0) (w : p.val.1 2 = if 2=i then 1 else 0) := mk i (by intro j; fin_cases j <;> assumption)
  by_cases h0 : p.val.1 0 = 0
  · by_cases h1 : p.val.1 1 = 0
    · exact aux 2 h0 h1 (by change p.val.1 2 = 1; linarith)
    · have h2 := d.resolve_left h1
      exact aux 1 h0 (by change p.val.1 1 = 1; linarith) h2
  · have h1 := c.resolve_left h0
    have h2 := e.resolve_left h0
    exact aux 0 (by change p.val.1 0 = 1; linarith) h1 h2
theorem OMA.solution : type_of% @OMA.S_mo_458260.main := by
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · apply Continuous.subtype_mk
    change Continuous (fun x : Circle × Plane => R x.1 x.2.val)
    unfold R rot; fun_prop
  · intro x; apply Subtype.ext; refine Prod.ext rfl ?_; funext i; fin_cases i <;> simp [F,R,rot]
  · intro s t x; apply Subtype.ext; refine Prod.ext rfl ?_; funext i; fin_cases i <;> simp [F,R,rot,mul_pow,mul_assoc,mul_comm,mul_left_comm]
  · let g (i : Fin 3) : {x : Plane // ∀ t,F t x=x} := ⟨point i, fun t => by apply Subtype.ext; refine Prod.ext rfl ?_; funext k; fin_cases k <;> simp [F,R,point,rot] <;> rfl⟩

    apply Nonempty.intro
    apply Equiv.symm
    apply Equiv.ofBijective g
    constructor
    · intro i j h
      have := congrArg (fun x : {x : Plane // ∀ t,F t x=x} => x.val.val.1 i) h
      simpa [g,point] using this
    · intro x; obtain ⟨i,hi⟩ := fix x.val x.property; exact ⟨i,Subtype.ext hi.symm⟩
