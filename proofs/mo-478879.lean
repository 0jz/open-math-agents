import OMAStatements.S_mo_478879
import Mathlib
open scoped TensorProduct
open Polynomial

private abbrev A := Polynomial ℚ

private abbrev T := A ⊗[ℚ] A

private noncomputable def q : T →ₐ[ℚ] A := Algebra.TensorProduct.lift (AlgHom.id ℚ A) (aeval (0 : A)) (fun _ _ => Commute.all ..)

private noncomputable abbrev m : T →ₐ[ℚ] A := Algebra.TensorProduct.lmul' (S := A) ℚ

private lemma ev_eq (t : T) : eval 0 (q t) = eval 0 (m t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a b => simp [q, m, Algebra.TensorProduct.lift_tmul, aeval_def, coeff_zero_eq_eval_zero]

theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  dsimp only
  letI : Algebra T A := m.toRingHom.toAlgebra
  refine ⟨inferInstance, ?_⟩
  intro h
  let f := Algebra.linearMap T A
  have sur : Function.Surjective f := fun a => ⟨a ⊗ₜ[ℚ] 1, by change m _ = a; simp [m]⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f (LinearMap.id : A →ₗ[T] A) sur
  let d : T := X ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] X
  have hd : m d = 0 := by simp [d,m]
  have hz : d • (1 : A) = 0 := by change m d * 1 = 0; simp [hd]
  have hz' := g.map_smul d (1 : A)
  rw [hz, map_zero] at hz'
  change 0 = d * g 1 at hz'
  have hh := congrArg q hz'
  have hq : q d = X := by simp [d,q]
  simp only [map_zero, map_mul, hq] at hh
  have he := ev_eq (g 1)
  have h1 : m (g 1) = 1 := DFunLike.congr_fun hg 1
  rw [(mul_eq_zero.mp hh.symm).resolve_left X_ne_zero, h1] at he
  simpa using he
