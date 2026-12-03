import OMAStatements.S_arxiv_2501_03025
import Mathlib

open scoped InnerProductSpace

private lemma sep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Set E} (h : Submodule.span ℝ B = ⊤) {x y : E} (p : ∀ b : B, ⟪x,b.val⟫_ℝ = ⟪y,b.val⟫_ℝ) : x = y := by
  have eq : innerₗ E x = innerₗ E y := LinearMap.ext_on h (fun b hb => p ⟨b,hb⟩)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left]
  exact sub_eq_zero.mpr (LinearMap.congr_fun eq _)

 theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main := by
  classical
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hA hB g q hp
  have liftx (x : E) : ∃ y : E, ∀ b : B, ⟪x,b.val⟫_ℝ = ⟪y,(q b).val⟫_ℝ := by
    have hx : x ∈ Submodule.span ℝ A := by rw [hA]; trivial
    induction hx using Submodule.span_induction with
    | mem a ha => exact ⟨(g ⟨a,ha⟩).val, hp ⟨a,ha⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ia ib =>
      obtain ⟨u,hu⟩ := ia
      obtain ⟨v,hv⟩ := ib
      exact ⟨u+v, fun t => by simp only [inner_add_left, hu t, hv t]⟩
    | smul r a _ ia =>
      obtain ⟨u,hu⟩ := ia
      exact ⟨r • u, fun t => by simp only [real_inner_smul_left, hu t]⟩
  let d := Module.Free.chooseBasis ℝ E
  let f := d.constr ℝ (fun i => (liftx (d i)).choose)
  have hf (x : E) (b : B) : ⟪x,b.val⟫_ℝ = ⟪f x,(q b).val⟫_ℝ := by
    have e : innerₗ E b.val = (innerₗ E (q b).val).comp f := by
      apply d.ext
      intro i
      change ⟪b.val,d i⟫_ℝ = ⟪(q b).val,f (d i)⟫_ℝ
      rw [real_inner_comm (d i), real_inner_comm (f (d i))]
      simpa [f] using (liftx (d i)).choose_spec b
    simpa only [real_inner_comm x, real_inner_comm (f x)] using (show ⟪b.val,x⟫_ℝ = ⟪(q b).val,f x⟫_ℝ from LinearMap.congr_fun e x)
  have inj : Function.Injective f := fun x y h => sep hB (fun b => by rw [hf x b,hf y b,h])
  let G := LinearEquiv.ofBijective f ⟨inj, LinearMap.surjective_of_injective inj⟩
  have hg (a : A) : G a = g a := by
    let z := G.symm (g a).val
    have hz : f z = (g a).val := G.apply_symm_apply _
    have ez : a.val = z := sep hB (fun b => by rw [hf z b,hz]; exact hp a b)
    change f a.val = _
    rw [ez,hz]
  let t := G.symm.toLinearMap.adjoint
  have ht (x y : E) : ⟪x,t y⟫_ℝ = ⟪G.symm x,y⟫_ℝ := LinearMap.adjoint_inner_right _ _ _
  have it : Function.Injective t := by
    intro x y h
    apply sep hA
    intro a
    rw [real_inner_comm a.val x, real_inner_comm a.val y, ← G.symm_apply_apply a.val, ← ht, ← ht, h]
  let Q := LinearEquiv.ofBijective t ⟨it, LinearMap.surjective_of_injective it⟩
  refine ⟨G,Q,hg,?_,rfl⟩
  intro b
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right]
  apply sub_eq_zero.mpr
  let x := Q b - (q b).val
  change ⟪x,t b⟫_ℝ = ⟪x,(q b).val⟫_ℝ
  rw [ht,hf (G.symm x) b]
  change ⟪G (G.symm x),_⟫_ℝ = _
  rw [G.apply_symm_apply]
