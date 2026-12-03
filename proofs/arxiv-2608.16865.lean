import OMAStatements.S_arxiv_2608_16865
import Mathlib
open TensorProduct OMA.S_arxiv_2608_16865
namespace BoxProof
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
abbrev Op (A : Type) [AddCommGroup A] [Module ℂ A] := A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A
variable (R : Op V) (S : Op W)
private lemma zz : ((0,0) : V × W) = 0 := rfl
private lemma ll (x y : V) : boxSum R S (((x,0) : V × W) ⊗ₜ[ℂ] (y,0)) = TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) (R (x ⊗ₜ[ℂ] y)) := by simp [boxSum, zz]
private lemma rr (x y : W) : boxSum R S (((0,x) : V × W) ⊗ₜ[ℂ] (0,y)) = TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) (S (x ⊗ₜ[ℂ] y)) := by simp [boxSum, zz]
private lemma lr (x : V) (y : W) : boxSum R S (((x,0) : V × W) ⊗ₜ[ℂ] (0,y)) = (0,y) ⊗ₜ[ℂ] (x,0) := by simp [boxSum, zz]
private lemma rl (x : W) (y : V) : boxSum R S (((0,x) : V × W) ⊗ₜ[ℂ] (y,0)) = (y,0) ⊗ₜ[ℂ] (0,x) := by simp [boxSum, zz]
private lemma splitInd {P : V × W → Prop} (z : V × W) (l : ∀ x, P (x,0)) (r : ∀ y, P (0,y)) (a : ∀ x y, P x → P y → P (x+y)) : P z := by
 simpa using a (z.1,0) (0,z.2) (l z.1) (r z.2)
private lemma pureCase (T : Op W) (i : V →ₗ[ℂ] W) (h : ∀ x y, T (i x ⊗ₜ[ℂ] i y) = TensorProduct.map i i (R (x ⊗ₜ[ℂ] y))) (yb : IsYB R) (x y z : V) :
 (R12 T ∘ₗ R23 T ∘ₗ R12 T) ((i x ⊗ₜ[ℂ] i y) ⊗ₜ[ℂ] i z) = (R23 T ∘ₗ R12 T ∘ₗ R23 T) ((i x ⊗ₜ[ℂ] i y) ⊗ₜ[ℂ] i z) := by
 let f := TensorProduct.map i i
 let g := TensorProduct.map f i
 have hf (u) : T (f u) = f (R u) := by
   induction u using TensorProduct.induction_on with
   | zero => simp
   | tmul x y => simpa [f] using h x y
   | add _ _ ha hb => simp only [map_add,ha,hb]
 have h₁ (u) : R12 T (g u) = g (R12 R u) := by
   induction u using TensorProduct.induction_on with
   | zero => simp
   | tmul a b => simp [g,R12,hf]
   | add _ _ ha hb => simp only [map_add,ha,hb]
 have h₂ (u) : R23 T (g u) = g (R23 R u) := by
   induction u using TensorProduct.induction_on with
   | zero => simp
   | add _ _ ha hb => simp only [map_add,ha,hb]
   | tmul a b =>
     induction a using TensorProduct.induction_on with
     | zero => simp
     | add _ _ ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
     | tmul x y =>
       simp [g,f,R23,h]
       generalize R (y ⊗ₜ[ℂ] b) = q
       induction q using TensorProduct.induction_on with
       | zero => simp
       | tmul => simp
       | add _ _ ha hb => simp only [map_add,TensorProduct.tmul_add,ha,hb]
 unfold IsYB at yb
 have e := congrArg (fun k : _ →ₗ[ℂ] _ => g (k ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))) yb
 simpa only [LinearMap.comp_apply, ← h₁, ← h₂, g, f, TensorProduct.map_tmul] using e
set_option maxHeartbeats 4000000 in
private lemma braid (hR : IsYB R) (hS : IsYB S) : IsYB (boxSum R S) := by
 unfold IsYB
 apply TensorProduct.ext'
 intro a z
 induction a using TensorProduct.induction_on with
 | zero => simp
 | add _ _ ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
 | tmul x y =>
   induction x using splitInd with
   | a _ _ ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
   | _ x =>
     induction y using splitInd with
     | a _ _ ha hb => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,ha,hb]
     | _ y =>
       induction z using splitInd with
       | a _ _ ha hb => simp only [TensorProduct.tmul_add,map_add,ha,hb]
       | _ z =>
         first
         | exact pureCase R (boxSum R S) (LinearMap.inl ℂ V W) (ll R S) hR x y z
         | exact pureCase S (boxSum R S) (LinearMap.inr ℂ V W) (rr R S) hS x y z
         | simp [R12,R23,ll,rr,lr,rl]
           first
           | generalize R (x ⊗ₜ[ℂ] y) = q
           | generalize R (x ⊗ₜ[ℂ] z) = q
           | generalize R (y ⊗ₜ[ℂ] z) = q
           | generalize S (x ⊗ₜ[ℂ] y) = q
           | generalize S (x ⊗ₜ[ℂ] z) = q
           | generalize S (y ⊗ₜ[ℂ] z) = q
           induction q using TensorProduct.induction_on with
           | zero => simp
           | tmul => simp [lr,rl]
           | add _ _ ha hb => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,ha,hb]
private lemma invBox (F : Op V) (G : Op W) (h : ∀ x, F (R x) = x) (k : ∀ x, G (S x) = x) : Function.LeftInverse (boxSum F G) (boxSum R S) := by
 have eqn : boxSum F G ∘ₗ boxSum R S = LinearMap.id := by
   apply TensorProduct.ext'
   intro x y
   induction x using splitInd with
   | a _ _ ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
   | _ x =>
     induction y using splitInd with
     | a _ _ ha hb => simp only [TensorProduct.tmul_add,map_add,ha,hb]
     | _ y =>
       simp only [LinearMap.comp_apply,LinearMap.id_apply,ll,rr,lr,rl]
       all_goals
         first
         | suffices hh : ∀ u, boxSum F G (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) u) = TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) (F u) by simpa [h] using hh (R (x ⊗ₜ[ℂ] y))
         | suffices hh : ∀ u, boxSum F G (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) u) = TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) (G u) by simpa [k] using hh (S (x ⊗ₜ[ℂ] y))
         intro u
         induction u using TensorProduct.induction_on with
         | zero => simp
         | tmul => simp [ll,rr]
         | add _ _ ha hb => simp only [map_add,ha,hb]
 exact fun x => LinearMap.congr_fun eqn x
end BoxProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16865.main := by
 intro V W _ _ _ _ R S hR hS
 refine ⟨BoxProof.braid R S hR hS, ?_⟩
 intro a b
 let e := LinearEquiv.ofBijective R a
 let d := LinearEquiv.ofBijective S b
 exact ⟨(BoxProof.invBox R S e.symm.toLinearMap d.symm.toLinearMap e.symm_apply_apply d.symm_apply_apply).injective, (BoxProof.invBox e.symm.toLinearMap d.symm.toLinearMap R S e.apply_symm_apply d.apply_symm_apply).surjective⟩
